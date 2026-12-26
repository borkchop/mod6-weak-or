/-
  First return to the section x = 0.
-/
import KnuthEx225.Reach

namespace KnuthEx225

/-- A section point, recorded by its last two coordinates. -/
def sectionPoint (m : Nat) (y z : Nat) (hy : y < m) (hz : z < m) (hm : m > 1) : Vertex m :=
  { x := 0, y := y, z := z
    hx := Nat.lt_trans Nat.zero_lt_one hm
    hy := hy, hz := hz }

/-- Search for the first return to `x = 0`, starting after one step. -/
def firstReturnAux (m : Nat) (hm : m > 1) : Nat → Vertex m → Vertex m
  | 0, v => v
  | fuel + 1, v =>
    let w := next m hm v
    if w.x = 0 then w else firstReturnAux m hm fuel w

/-- First return of a section point to the section. -/
def firstReturn (m : Nat) (hm : m > 1) (y z : Nat) (hy : y < m) (hz : z < m) : Vertex m :=
  firstReturnAux m hm (3 * (3 * (m - 1) + 1) + 3) (sectionPoint m y z hy hz hm)

theorem firstReturnAux_section (m : Nat) (hm : m > 1) (fuel : Nat) (v : Vertex m)
    (h : ∃ k, 1 ≤ k ∧ k ≤ fuel ∧ (iterate (next m hm) k v).x = 0 ∧
      ∀ j, 1 ≤ j → j < k → (iterate (next m hm) j v).x ≠ 0) :
    (firstReturnAux m hm fuel v).x = 0 := by
  induction fuel generalizing v with
  | zero =>
    rcases h with ⟨k, hk1, hk2, _, _⟩
    omega
  | succ fuel ih =>
    rcases h with ⟨k, hk1, hk2, hx, hmin⟩
    by_cases hnext : (next m hm v).x = 0
    · simp [firstReturnAux, hnext]
    · have hk2' : 2 ≤ k := by
        by_cases hk : k = 1
        · subst hk
          have : (iterate (next m hm) 1 v).x = 0 := hx
          simp [iterate] at this
          exact False.elim (hnext this)
        · omega
      have hrec : ∃ k', 1 ≤ k' ∧ k' ≤ fuel ∧
          (iterate (next m hm) k' (next m hm v)).x = 0 ∧
          ∀ j, 1 ≤ j → j < k' → (iterate (next m hm) j (next m hm v)).x ≠ 0 := by
        refine ⟨k - 1, by omega, by omega, ?_, ?_⟩
        · have heq : iterate (next m hm) (k - 1) (next m hm v) = iterate (next m hm) k v := by
            have hs := iterate_succ' (next m hm) (k - 1) v
            have hk' : k - 1 + 1 = k := by omega
            rw [hk'] at hs
            exact hs.symm
          rw [heq]
          exact hx
        · intro j hj1 hj2
          have hne := hmin (j + 1) (by omega) (by omega)
          have heq : iterate (next m hm) (j + 1) v = iterate (next m hm) j (next m hm v) :=
            iterate_succ' (next m hm) j v
          rw [← heq]
          exact hne
      have hres := ih (next m hm v) hrec
      simp [firstReturnAux, hnext, hres]

/-- If the walk first returns after exactly `n` steps, the search finds that vertex. -/
theorem firstReturnAux_eq (m : Nat) (hm : m > 1) (fuel n : Nat) (v target : Vertex m)
    (hn1 : 1 ≤ n) (hnf : n ≤ fuel)
    (hhit : iterate (next m hm) n v = target)
    (hx : target.x = 0)
    (hmin : ∀ j, 1 ≤ j → j < n → (iterate (next m hm) j v).x ≠ 0) :
    firstReturnAux m hm fuel v = target := by
  induction fuel generalizing v n with
  | zero => omega
  | succ fuel ih =>
    by_cases h1 : n = 1
    · subst h1
      have : next m hm v = target := by simpa [iterate] using hhit
      have hx' : (next m hm v).x = 0 := by simp [this, hx]
      unfold firstReturnAux
      rw [ite_eq_left hx']
      exact this
    · have hn2 : 2 ≤ n := by omega
      have hnext : (next m hm v).x ≠ 0 := by
        have := hmin 1 (by omega) (by omega)
        simpa [iterate] using this
      have hhit' : iterate (next m hm) (n - 1) (next m hm v) = target := by
        have hs := iterate_succ' (next m hm) (n - 1) v
        have hn' : n - 1 + 1 = n := by omega
        rw [hn'] at hs
        rw [← hs, hhit]
      have hmin' : ∀ j, 1 ≤ j → j < n - 1 → (iterate (next m hm) j (next m hm v)).x ≠ 0 := by
        intro j hj1 hj2
        have hne := hmin (j + 1) (by omega) (by omega)
        have heq := iterate_succ' (next m hm) j v
        rw [← heq]
        exact hne
      have hn1' : 1 ≤ n - 1 := by omega
      have hnf' : n - 1 ≤ fuel := by omega
      have hrec := ih (n - 1) (next m hm v) hn1' hnf' hhit' hmin'
      simp [firstReturnAux, hnext, hrec]

theorem bump_zero_zero (m : Nat) (hm : m > 1) : bump m 0 0 = true := by
  have hk : m / 2 + 1 ≥ 2 := k_ge_two m hm
  simp [bump]

theorem save_zero_nonzero (m z : Nat) (hz : z ≠ 0) : bump m 0 z = false := by
  simp [bump, hz]

theorem bump_y_zero (m y : Nat) (hy1 : 1 ≤ y) (hyk : y < m / 2 + 1) : bump m y 0 = true := by
  simp [bump]
  omega

theorem save_high_low (m y z : Nat) (hy : m / 2 + 1 ≤ y) (hz : z < m / 2 + 1)
    (hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ z = 1 ∧ m / 2 + 2 ≤ y)) :
    bump m y z = false := by
  have hsave : ((y ≥ m / 2 + 1 && z < m / 2 + 1) || (y == 0 && z != 0) || (z == 1 && y ≥ 2)) = true := by
    simp [hy, hz]
  have hnot : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ z = 1 ∧ m / 2 + 2 ≤ y) := hex
  simp [bump, hsave]
  intro hodd hm7 hz1
  have : ¬ m / 2 + 2 ≤ y := by
    intro hy2
    exact hnot ⟨hodd, hm7, hz1, hy2⟩
  omega

theorem save_z_one (m y : Nat) (hy : 2 ≤ y)
    (hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ y)) :
    bump m y 1 = false := by
  have hsave : ((y ≥ m / 2 + 1 && (1 : Nat) < m / 2 + 1) || (y == 0 && (1 : Nat) != 0) || ((1 : Nat) == 1 && y ≥ 2)) = true := by
    simp [hy]
  simp [bump, hsave]
  refine ⟨?_, ?_⟩
  · intro hodd hm7
    have : ¬ m / 2 + 2 ≤ y := by
      intro hy2
      exact hex ⟨hodd, hm7, hy2⟩
    omega
  · intro _ _
    exact hy

/-- One explicit step, packaged as a vertex equality. -/
theorem next_eq_of (m : Nat) (hm : m > 1) (v w : Vertex m)
    (hx : w.x = v.y) (hy : w.y = v.z)
    (hz : w.z = if bump m v.y v.z then (v.x + 1) % m else v.x) :
    next m hm v = w := by
  apply Vertex.ext
  · simp [next_x, hx]
  · simp [next_y, hy]
  · by_cases hb : bump m v.y v.z = true
    · have := next_z_bump m hm v hb
      simp [hb] at hz
      simp [this, hz]
    · have hf : bump m v.y v.z = false := by
        cases hbb : bump m v.y v.z
        · rfl
        · simp [hbb] at hb
      have := next_z_save m hm v hf
      simp [hf] at hz
      simp [this, hz]

/-- Return from `(0, 0, 0)` is `(0, 0, 1)`. -/
theorem return_origin (m : Nat) (hm : m > 1) :
    firstReturn m hm 0 0 (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)
      = sectionPoint m 0 1 (Nat.lt_trans Nat.zero_lt_one hm)
          (by have : 1 < m := hm; exact this) hm := by
  let v := sectionPoint m 0 0 (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm) hm
  have hb : bump m v.y v.z = true := by
    simp [v, sectionPoint, bump_zero_zero m hm]
  have hnext : next m hm v =
      sectionPoint m 0 1 (Nat.lt_trans Nat.zero_lt_one hm) (by omega) hm := by
    apply Vertex.ext
    · simp [next_x, v, sectionPoint]
    · simp [next_y, v, sectionPoint]
    · have hz := next_z_bump m hm v hb
      have : (v.x + 1) % m = 1 := by
        simp [v, sectionPoint]
        exact Nat.mod_eq_of_lt (by omega)
      simp [hz, this, sectionPoint]
  unfold firstReturn
  apply firstReturnAux_eq m hm _ 1 v _ (by omega) (by omega)
  · simpa [iterate] using hnext
  · simp [sectionPoint]
  · intro j hj1 hj2; omega

/-- Return from `(0, 0, z)` with `z ≠ 0` is `(0, z, 0)`. -/
theorem return_row0 (m : Nat) (hm : m > 1) (z : Nat) (hz : z < m) (hz0 : z ≠ 0) :
    firstReturn m hm 0 z (Nat.lt_trans Nat.zero_lt_one hm) hz
      = sectionPoint m z 0 hz (Nat.lt_trans Nat.zero_lt_one hm) hm := by
  let v := sectionPoint m 0 z (Nat.lt_trans Nat.zero_lt_one hm) hz hm
  have hb : bump m v.y v.z = false := by
    simp [v, sectionPoint, save_zero_nonzero m z hz0]
  have hnext : next m hm v = sectionPoint m z 0 hz (Nat.lt_trans Nat.zero_lt_one hm) hm := by
    apply Vertex.ext
    · simp [next_x, v, sectionPoint]
    · simp [next_y, v, sectionPoint]
    · have := next_z_save m hm v hb
      simpa [v, sectionPoint] using this
  unfold firstReturn
  apply firstReturnAux_eq m hm _ 1 v _ (by omega) (by omega)
  · simpa [iterate] using hnext
  · simp [sectionPoint]
  · intro j hj1 hj2; omega

theorem mod_succ (m x : Nat) (h : x + 1 < m) : (x + 1) % m = x + 1 :=
  Nat.mod_eq_of_lt h

/-- Column `z = 0`, low rows: return is `(1, y)`. -/
theorem return_col0_low (m : Nat) (hm : m > 1) (y : Nat) (hy : y < m)
    (hy1 : 1 ≤ y) (hyk : y < m / 2 + 1) :
    firstReturn m hm y 0 hy (Nat.lt_trans Nat.zero_lt_one hm)
      = sectionPoint m 1 y (by omega) hy hm := by
  let v0 := sectionPoint m y 0 hy (Nat.lt_trans Nat.zero_lt_one hm) hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_y_zero m y hy1 hyk
  let v1 : Vertex m :=
    { x := y, y := 0, z := 1
      hx := hy
      hy := Nat.lt_trans Nat.zero_lt_one hm
      hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz := next_z_bump m hm v0 hb0
      have : (v0.x + 1) % m = 1 := by
        simp [v0, sectionPoint]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hz, this]
  have hb1 : bump m v1.y v1.z = false := by
    simpa [v1] using save_zero_nonzero m 1 (by omega)
  let v2 := sectionPoint m 1 y (by omega) hy hm
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2, sectionPoint]
    · simp [next_y, v1, v2, sectionPoint]
    · have hz := next_z_save m hm v1 hb1
      rw [hz]
      simp [v1, v2, sectionPoint]
  have hhit : iterate (next m hm) 2 v0 = v2 := by
    simp [iterate, h1, h2]
  have hmin : ∀ j, 1 ≤ j → j < 2 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 := by omega
    subst this
    simp [iterate, h1, v1]
    omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 2 v0 v2 (by omega) (by omega) hhit (by simp [v2, sectionPoint]) hmin

/-- Column `z = 0`, high rows below `m-1`: return is `(0, y+1)`. -/
theorem return_col0_high (m : Nat) (hm : m > 1) (y : Nat) (hy : y < m)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) :
    firstReturn m hm y 0 hy (Nat.lt_trans Nat.zero_lt_one hm)
      = sectionPoint m 0 (y + 1) (Nat.lt_trans Nat.zero_lt_one hm) hylast hm := by
  let v0 := sectionPoint m y 0 hy (Nat.lt_trans Nat.zero_lt_one hm) hm
  have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ (0 : Nat) = 1 ∧ m / 2 + 2 ≤ y) := by omega
  have hb0 : bump m v0.y v0.z = false := by
    simpa [v0, sectionPoint] using save_high_low m y 0 hyk (by omega) hex
  let v1 : Vertex m :=
    { x := y, y := 0, z := 0
      hx := hy
      hy := Nat.lt_trans Nat.zero_lt_one hm
      hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz := next_z_save m hm v0 hb0
      rw [hz]
      simp [v0, v1, sectionPoint]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_zero_zero m hm
  let v2 := sectionPoint m 0 (y + 1) (Nat.lt_trans Nat.zero_lt_one hm) hylast hm
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2, sectionPoint]
    · simp [next_y, v1, v2, sectionPoint]
    · have hz := next_z_bump m hm v1 hb1
      have : (v1.x + 1) % m = y + 1 := by
        simp [v1]
        exact Nat.mod_eq_of_lt hylast
      simp [hz, this, v2, sectionPoint]
  have hhit : iterate (next m hm) 2 v0 = v2 := by simp [iterate, h1, h2]
  have hmin : ∀ j, 1 ≤ j → j < 2 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 := by omega
    subst this
    simp [iterate, h1, v1]
    omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 2 v0 v2 (by omega) (by omega) hhit (by simp [v2, sectionPoint]) hmin

/-- Column `z = 0`, last row: return is the origin. -/
theorem return_col0_last (m : Nat) (hm : m > 1) (hm3 : 3 ≤ m) :
    firstReturn m hm (m - 1) 0 (Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hm) (by omega))
        (Nat.lt_trans Nat.zero_lt_one hm)
      = sectionPoint m 0 0 (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm) hm := by
  have hy : m - 1 < m := Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hm) (by omega)
  have hyk : m / 2 + 1 ≤ m - 1 := by omega
  let v0 := sectionPoint m (m - 1) 0 hy (Nat.lt_trans Nat.zero_lt_one hm) hm
  have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ (0 : Nat) = 1 ∧ m / 2 + 2 ≤ m - 1) := by omega
  have hb0 : bump m v0.y v0.z = false := by
    simpa [v0, sectionPoint] using save_high_low m (m - 1) 0 hyk (by omega) hex
  let v1 : Vertex m :=
    { x := m - 1, y := 0, z := 0
      hx := hy
      hy := Nat.lt_trans Nat.zero_lt_one hm
      hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz := next_z_save m hm v0 hb0
      rw [hz]
      simp [v0, v1, sectionPoint]
  have hb1 : bump m v1.y v1.z = true := by simpa [v1] using bump_zero_zero m hm
  let v2 := sectionPoint m 0 0 (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm) hm
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2, sectionPoint]
    · simp [next_y, v1, v2, sectionPoint]
    · have hz := next_z_bump m hm v1 hb1
      have : (v1.x + 1) % m = 0 := by
        simp [v1]
        have : m - 1 + 1 = m := by omega
        simp [this]
      simp [hz, this, v2, sectionPoint]
  have hhit : iterate (next m hm) 2 v0 = v2 := by simp [iterate, h1, h2]
  have hmin : ∀ j, 1 ≤ j → j < 2 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 := by omega
    subst this
    simp [iterate, h1, v1]
    omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 2 v0 v2 (by omega) (by omega) hhit (by simp [v2, sectionPoint]) hmin

/-- Column `z = 1`, rows that save on `(y, 1)` and are below `m-1`. -/
theorem return_col1_mid (m : Nat) (hm : m > 1) (y : Nat) (hy : y < m)
    (hy2 : 2 ≤ y) (hylast : y + 1 < m)
    (hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ y)) :
    firstReturn m hm y 1 hy (by omega)
      = sectionPoint m (y + 1) 1 hylast (by omega) hm := by
  let v0 := sectionPoint m y 1 hy (by omega) hm
  have hb0 : bump m v0.y v0.z = false := by
    simpa [v0, sectionPoint] using save_z_one m y hy2 hex
  let v1 : Vertex m :=
    { x := y, y := 1, z := 0
      hx := hy
      hy := by omega
      hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz := next_z_save m hm v0 hb0
      rw [hz]
      simp [v0, v1, sectionPoint]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_of_y_one m 0 hm
  let v2 : Vertex m :=
    { x := 1, y := 0, z := y + 1
      hx := by omega
      hy := Nat.lt_trans Nat.zero_lt_one hm
      hz := hylast }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz := next_z_bump m hm v1 hb1
      have : (v1.x + 1) % m = y + 1 := by
        simp [v1]
        exact Nat.mod_eq_of_lt hylast
      rw [hz, this]
  have hb2 : bump m v2.y v2.z = false := by
    simpa [v2] using save_zero_nonzero m (y + 1) (by omega)
  let v3 := sectionPoint m (y + 1) 1 hylast (by omega) hm
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3, sectionPoint]
    · simp [next_y, v2, v3, sectionPoint]
    · have hz := next_z_save m hm v2 hb2
      rw [hz]
      simp [v2, v3, sectionPoint]
  have hhit : iterate (next m hm) 3 v0 = v3 := by simp [iterate, h1, h2, h3]
  have hmin : ∀ j, 1 ≤ j → j < 3 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with hj | hj
    · subst hj
      simp [iterate, h1, v1]
      omega
    · subst hj
      simp [iterate, h1, h2, v2]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 3 v0 v3 (by omega) (by omega) hhit (by simp [v3, sectionPoint]) hmin

/-- High block, rows below `m-1` and columns `1 ≤ z < k`, when the first step saves. -/
theorem return_high_mid (m : Nat) (hm : m > 1) (y z : Nat) (hy : y < m) (hz : z < m)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) (hz1 : 1 ≤ z) (hzk : z < m / 2 + 1)
    (hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ z = 1 ∧ m / 2 + 2 ≤ y)) :
    firstReturn m hm y z hy hz = sectionPoint m (y + 1) z hylast hz hm := by
  let v0 := sectionPoint m y z hy hz hm
  have hb0 : bump m v0.y v0.z = false := by
    simpa [v0, sectionPoint] using save_high_low m y z hyk hzk hex
  let v1 : Vertex m :=
    { x := y, y := z, z := 0
      hx := hy, hy := hz
      hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hzs := next_z_save m hm v0 hb0
      rw [hzs]
      simp [v0, v1, sectionPoint]
  have hb1 : bump m v1.y v1.z = true := by
    -- suffix (z, 0): if z = 0 this would be (0,0), but z ≥ 1. If z < k, (z,0) bumps unless z = 0.
    by_cases hz0 : z = 0
    · omega
    · by_cases hzk' : z < m / 2 + 1
      · -- z ≥ 1 and z < k, so not a high-low save, and first coordinate is not 0
        have : bump m z 0 = true := by
          simp [bump]
          omega
        simpa [v1] using this
      · omega
  let v2 : Vertex m :=
    { x := z, y := 0, z := y + 1
      hx := hz
      hy := Nat.lt_trans Nat.zero_lt_one hm
      hz := hylast }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hzb := next_z_bump m hm v1 hb1
      have : (v1.x + 1) % m = y + 1 := by
        simp [v1]
        exact Nat.mod_eq_of_lt hylast
      rw [hzb, this]
  have hb2 : bump m v2.y v2.z = false := by
    simpa [v2] using save_zero_nonzero m (y + 1) (by omega)
  let v3 := sectionPoint m (y + 1) z hylast hz hm
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3, sectionPoint]
    · simp [next_y, v2, v3, sectionPoint]
    · have hzs := next_z_save m hm v2 hb2
      rw [hzs]
      simp [v2, v3, sectionPoint]
  have hhit : iterate (next m hm) 3 v0 = v3 := by simp [iterate, h1, h2, h3]
  have hmin : ∀ j, 1 ≤ j → j < 3 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with hj | hj
    · subst hj
      simp [iterate, h1, v1]
      omega
    · subst hj
      simp [iterate, h1, h2, v2]
      omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 3 v0 v3 (by omega) (by omega) hhit (by simp [v3, sectionPoint]) hmin

theorem bump_diag (m t : Nat) (hm : m > 1) (ht1 : 1 ≤ t) (htm : t < m) : bump m t t = true := by
  by_cases ht : t = 1
  · subst ht
    exact bump_of_y_one m 1 hm
  · have ht2 : 2 ≤ t := by omega
    -- suffix (t,t) is not a save suffix
    simp [bump]
    omega

/-- The diagonal climb from `(t,t,t)` reaches `(t+1,t+1,t+1)` in three bumps. -/
theorem diag_step (m : Nat) (hm : m > 1) (t : Nat) (ht1 : 1 ≤ t) (ht : t + 1 < m) :
    next m hm (next m hm (next m hm
      { x := t, y := t, z := t, hx := by omega, hy := by omega, hz := by omega }))
      = { x := t + 1, y := t + 1, z := t + 1, hx := ht, hy := ht, hz := ht } := by
  let a : Vertex m := { x := t, y := t, z := t, hx := by omega, hy := by omega, hz := by omega }
  have hba : bump m a.y a.z = true := by simpa [a] using bump_diag m t hm ht1 (by omega)
  let b : Vertex m := { x := t, y := t, z := t + 1, hx := by omega, hy := by omega, hz := ht }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b]
    · simp [next_y, a, b]
    · have hz := next_z_bump m hm a hba
      have : (a.x + 1) % m = t + 1 := by
        simp [a]
        exact Nat.mod_eq_of_lt ht
      rw [hz, this]
  -- suffix (t, t+1) bumps
  have hbb : bump m b.y b.z = true := by
    by_cases ht' : t = 1
    · subst ht'
      simpa [b] using bump_of_y_one m 2 hm
    · have ht2 : 2 ≤ t := by omega
      simp [bump, b]
      omega
  let c : Vertex m := { x := t, y := t + 1, z := t + 1, hx := by omega, hy := ht, hz := ht }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz := next_z_bump m hm b hbb
      have : (b.x + 1) % m = t + 1 := by
        simp [b]
        exact Nat.mod_eq_of_lt ht
      rw [hz, this]
  have hbcmp : bump m c.y c.z = true := by
    simpa [c] using bump_diag m (t + 1) hm (by omega) ht
  let d : Vertex m := { x := t + 1, y := t + 1, z := t + 1, hx := ht, hy := ht, hz := ht }
  have hcd : next m hm c = d := by
    apply Vertex.ext
    · simp [next_x, c, d]
    · simp [next_y, c, d]
    · have hz := next_z_bump m hm c hbcmp
      have : (c.x + 1) % m = t + 1 := by
        simp [c]
        exact Nat.mod_eq_of_lt ht
      rw [hz, this]
  rw [hab, hbc, hcd]

def diagVertex (m t : Nat) (ht : t < m) : Vertex m :=
  { x := t, y := t, z := t, hx := ht, hy := ht, hz := ht }

theorem diag_iterate (m : Nat) (hm : m > 1) (t n : Nat)
    (ht1 : 1 ≤ t) (hbound : t + n < m) :
    iterate (next m hm) (3 * n) (diagVertex m t (by omega))
      = diagVertex m (t + n) (by omega) := by
  induction n with
  | zero => simp [diagVertex]
  | succ n ih =>
    have hbound' : t + n < m := by omega
    have hstep := diag_step m hm (t + n) (by omega) (by omega)
    have hmul : 3 * (n + 1) = 3 * n + 3 := by omega
    rw [hmul, iterate_add]
    have ih' := ih hbound'
    rw [ih']
    -- three steps from (t+n, t+n, t+n)
    have h3 : iterate (next m hm) 3 (diagVertex m (t + n) (by omega))
        = diagVertex m (t + n + 1) (by omega) := by
      simpa [diagVertex, iterate] using hstep
    simpa [Nat.add_assoc] using h3

/-- Return from `(0, 1, 1)` is `(0, m-1, m-1)`. -/
theorem return_one_one (m : Nat) (hm : m > 1) (hm3 : 3 ≤ m) :
    firstReturn m hm 1 1 (by omega) (by omega)
      = sectionPoint m (m - 1) (m - 1) (by omega) (by omega) hm := by
  let v0 := sectionPoint m 1 1 (by omega) (by omega) hm
  -- first step bumps to (1,1,1)
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_of_y_one m 1 hm
  have hstart : next m hm v0 = diagVertex m 1 (by omega) := by
    apply Vertex.ext
    · simp [next_x, v0, diagVertex, sectionPoint]
    · simp [next_y, v0, diagVertex, sectionPoint]
    · have hz := next_z_bump m hm v0 hb0
      have : (v0.x + 1) % m = 1 := by
        simp [v0, sectionPoint]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hz, this]
      simp [diagVertex]
  have hclimb : iterate (next m hm) (3 * (m - 2)) (diagVertex m 1 (by omega))
      = diagVertex m (m - 1) (by omega) := by
    have h := diag_iterate m hm 1 (m - 2) (by omega) (by omega)
    have : 1 + (m - 2) = m - 1 := by omega
    simpa [this] using h
  -- from (m-1,m-1,m-1) three more steps reach (0, m-1, m-1)
  let vlast := diagVertex m (m - 1) (by omega)
  have hblast : bump m vlast.y vlast.z = true := by
    simpa [vlast, diagVertex] using bump_diag m (m - 1) hm (by omega) (by omega)
  let w1 : Vertex m :=
    { x := m - 1, y := m - 1, z := 0
      hx := by omega, hy := by omega
      hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hw1 : next m hm vlast = w1 := by
    apply Vertex.ext
    · simp [next_x, vlast, w1, diagVertex]
    · simp [next_y, vlast, w1, diagVertex]
    · have hz := next_z_bump m hm vlast hblast
      have : (vlast.x + 1) % m = 0 := by
        simp [vlast, diagVertex]
        have : m - 1 + 1 = m := by omega
        simp [this]
      rw [hz, this]
  have hbw1 : bump m w1.y w1.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ (0 : Nat) = 1 ∧ m / 2 + 2 ≤ m - 1) := by omega
    simpa [w1] using save_high_low m (m - 1) 0 (by omega) (by omega) hex
  let w2 : Vertex m :=
    { x := m - 1, y := 0, z := m - 1
      hx := by omega
      hy := Nat.lt_trans Nat.zero_lt_one hm
      hz := by omega }
  have hw2 : next m hm w1 = w2 := by
    apply Vertex.ext
    · simp [next_x, w1, w2]
    · simp [next_y, w1, w2]
    · have hz := next_z_save m hm w1 hbw1
      rw [hz]
  have hbw2 : bump m w2.y w2.z = false := by
    simpa [w2] using save_zero_nonzero m (m - 1) (by omega)
  let w3 := sectionPoint m (m - 1) (m - 1) (by omega) (by omega) hm
  have hw3 : next m hm w2 = w3 := by
    apply Vertex.ext
    · simp [next_x, w2, w3, sectionPoint]
    · simp [next_y, w2, w3, sectionPoint]
    · have hz := next_z_save m hm w2 hbw2
      rw [hz]
      simp [w2, w3, sectionPoint]
  -- total steps: 1 + 3*(m-2) + 3 = 3*m - 2
  let n := 1 + 3 * (m - 2) + 3
  have hhit : iterate (next m hm) n v0 = w3 := by
    have h1 : iterate (next m hm) 1 v0 = diagVertex m 1 (by omega) := by
      simpa [iterate] using hstart
    have hA : iterate (next m hm) (1 + 3 * (m - 2)) v0
        = diagVertex m (m - 1) (by omega) := by
      rw [iterate_add, h1, hclimb]
    have hB : iterate (next m hm) 3 (diagVertex m (m - 1) (by omega)) = w3 := by
      simp [iterate, hw1, hw2, hw3, vlast]
    calc
      iterate (next m hm) n v0
          = iterate (next m hm) 3 (iterate (next m hm) (1 + 3 * (m - 2)) v0) := by
            simp [n, iterate_add]
      _ = iterate (next m hm) 3 (diagVertex m (m - 1) (by omega)) := by rw [hA]
      _ = w3 := hB
  -- intermediate first coordinates stay nonzero: the climb stays on positive diagonals,
  -- and the three exit vertices have first coordinate m-1.
  have hmin : ∀ j, 1 ≤ j → j < n → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hjn
    -- split into the climb and the exit
    by_cases hclimbj : j ≤ 1 + 3 * (m - 2)
    · -- during the climb, x is at least 1
      have hxpos : 1 ≤ (iterate (next m hm) j v0).x := by
        -- use the explicit form of the first 1+3*(m-2) steps via the diagonal description
        -- The walk starts at (0,1,1) and after one step is on the diagonal.
        -- We prove a coarser fact: every vertex in this prefix has x ≠ 0, by cases on the phase.
        let t := (j - 1) / 3
        let r := (j - 1) % 3
        have ht : t ≤ m - 2 := by
          have : j - 1 ≤ 3 * (m - 2) := by omega
          exact Nat.div_le_of_le_mul (by omega)
        have hform : iterate (next m hm) j v0 =
            iterate (next m hm) r (diagVertex m (1 + t) (by omega)) := by
          have hj : j = 1 + (3 * t + r) := by
            have hdiv : j - 1 = 3 * t + r := by
              have := Nat.div_add_mod (j - 1) 3
              simpa [t, r, Nat.mul_comm] using this.symm
            omega
          have h1 : iterate (next m hm) 1 v0 = diagVertex m 1 (by omega) := by
            simpa [iterate] using hstart
          have hd := diag_iterate m hm 1 t (by omega) (by
            have : 1 + t < m := by omega
            exact this)
          calc
            iterate (next m hm) j v0
                = iterate (next m hm) (1 + (3 * t + r)) v0 := by rw [hj]
            _ = iterate (next m hm) (3 * t + r) (iterate (next m hm) 1 v0) := by
                  rw [iterate_add]
            _ = iterate (next m hm) (3 * t + r) (diagVertex m 1 (by omega)) := by rw [h1]
            _ = iterate (next m hm) r (iterate (next m hm) (3 * t) (diagVertex m 1 (by omega))) := by
                  rw [iterate_add]
            _ = iterate (next m hm) r (diagVertex m (1 + t) (by omega)) := by rw [hd]
        have hx : (iterate (next m hm) r (diagVertex m (1 + t) (by omega))).x = 1 + t := by
          have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
            have : r < 3 := Nat.mod_lt _ (by omega)
            omega
          rcases hr with hr | hr | hr
          · rw [hr]; simp [iterate, diagVertex]
          · rw [hr]; simp [iterate, next_x, diagVertex]
          · rw [hr]
            simp [iterate, next_x, next_y, diagVertex]
        rw [hform, hx]
        omega
      omega
    · have hj : j = 1 + 3 * (m - 2) + 1 ∨ j = 1 + 3 * (m - 2) + 2 := by omega
      have hA : iterate (next m hm) (1 + 3 * (m - 2)) v0 = vlast := by
        have h1 : iterate (next m hm) 1 v0 = diagVertex m 1 (by omega) := by
          simpa [iterate] using hstart
        rw [iterate_add, h1, hclimb]
      rcases hj with hj | hj
      · have hstep : iterate (next m hm) j v0 = w1 := by
          rw [hj]
          rw [show 1 + 3 * (m - 2) + 1 = (1 + 3 * (m - 2)) + 1 by omega, iterate_add, hA]
          simpa [iterate] using hw1
        rw [hstep]
        simp [w1]
        omega
      · have hstep : iterate (next m hm) j v0 = w2 := by
          rw [hj]
          rw [show 1 + 3 * (m - 2) + 2 = (1 + 3 * (m - 2)) + 2 by omega, iterate_add, hA]
          simp [iterate, hw1, hw2]
        rw [hstep]
        simp [w2]
        omega
  unfold firstReturn
  have hnle : n ≤ 3 * (3 * (m - 1) + 1) + 3 := by
    simp [n]
    omega
  exact firstReturnAux_eq m hm _ n v0 w3 (by omega) hnle hhit (by simp [w3, sectionPoint]) hmin

theorem bump_high_column (m y z : Nat) (hm : m > 1) (hyk : m / 2 + 1 ≤ y) (hzk : m / 2 + 1 ≤ z) :
    bump m y z = true := by
  simp [bump]
  right
  refine ⟨⟨Or.inr hzk, ?_⟩, ?_⟩
  · left; omega
  · left; omega

/-- One three-step block for an even high return with `z ≥ k`. -/
theorem high_hi_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (y z t : Nat)
    (hy : y < m) (hyk : m / 2 + 1 ≤ y) (hzk : m / 2 + 1 ≤ z)
    (ht : t + 1 < m / 2 + 1) (hzt : z + t < m) :
    let a : Vertex m := { x := t, y := y, z := z + t, hx := by omega, hy := hy, hz := hzt }
    next m hm (next m hm (next m hm a)) =
      { x := t + 1, y := y, z := (z + t + 1) % m
        hx := by omega, hy := hy, hz := Nat.mod_lt _ (by omega) } := by
  let a : Vertex m := { x := t, y := y, z := z + t, hx := by omega, hy := hy, hz := hzt }
  have hba : bump m a.y a.z = true := by
    simpa [a] using bump_high_column m y (z + t) hm hyk (by omega)
  let b : Vertex m :=
    { x := y, y := z + t, z := t + 1, hx := hy, hy := hzt, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b]
    · simp [next_y, a, b]
    · have hz := next_z_bump m hm a hba
      have : (a.x + 1) % m = t + 1 := by
        simp [a]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hz, this]
  have hbb : bump m b.y b.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ t + 1 = 1 ∧ m / 2 + 2 ≤ z + t) := by
      intro h; omega
    simpa [b] using save_high_low m (z + t) (t + 1) (by omega) ht hex
  let c : Vertex m :=
    { x := z + t, y := t + 1, z := y, hx := hzt, hy := by omega, hz := hy }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz := next_z_save m hm b hbb
      rw [hz]
  have hbcmp : bump m c.y c.z = true := by
    by_cases ht0 : t + 1 = 1
    · simpa [c, ht0] using bump_of_y_one m y hm
    · have ht2 : 2 ≤ t + 1 := by omega
      -- suffix (t+1, y): y ≥ k, so the high-low save needs y < k, impossible.
      -- z = y is not 1 in the cases that matter? y ≥ k ≥ 2, so y ≠ 1. first coord ≠ 0.
      simp [bump, c]
      right
      refine ⟨Or.inr hyk, ?_⟩
      left
      omega
  have hnextz : (c.x + 1) % m = z + t + 1 ∨ (c.x + 1) % m = 0 ∧ z + t + 1 = m := by
    by_cases hwrap : z + t + 1 = m
    · right
      constructor
      · simp [c, hwrap, Nat.mod_self]
      · exact hwrap
    · left
      have : z + t + 1 < m := by omega
      simp [c]
      exact Nat.mod_eq_of_lt this
  have hcd : next m hm c =
      { x := t + 1, y := y, z := (z + t + 1) % m
        hx := by omega, hy := hy, hz := Nat.mod_lt _ (by omega) } := by
    apply Vertex.ext
    · simp [next_x, c]
    · simp [next_y, c]
    · have hz := next_z_bump m hm c hbcmp
      simpa [c] using hz
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

def highState (m y z t : Nat) (hy : y < m) (hm : 0 < m) : Vertex m :=
  { x := t % m, y := y, z := (z + t) % m
    hx := Nat.mod_lt _ hm, hy := hy, hz := Nat.mod_lt _ hm }

theorem even_k_sub (m : Nat) (heven : m % 2 = 0) (hm : m > 1) :
    m - (m / 2 + 1) = m / 2 - 1 := by
  omega

/-- Even high return: `(y, z)` with `y ≥ k` and `z ≥ k` returns to `(m - z, y)`. -/
theorem return_high_hi_even (m : Nat) (hm : m > 1) (heven : m % 2 = 0)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hyk : m / 2 + 1 ≤ y) (hzk : m / 2 + 1 ≤ z) :
    firstReturn m hm y z hy hz = sectionPoint m (m - z) y (by omega) hy hm := by
  let v0 := sectionPoint m y z hy hz hm
  have hblocks : ∀ n, n ≤ m - z →
      iterate (next m hm) (3 * n) v0 =
        highState m y z n hy (by omega) := by
    intro n
    induction n with
    | zero =>
      intro _
      apply Vertex.ext
      · simp [v0, sectionPoint, highState, iterate]
      · simp [v0, sectionPoint, highState, iterate]
      · simp [v0, sectionPoint, highState, iterate, Nat.mod_eq_of_lt hz]
    | succ n ih =>
      intro hn
      have hn' : n ≤ m - z := by omega
      have hprev := ih hn'
      have ht : n + 1 < m / 2 + 1 := by
        have hmz : m - z ≤ m / 2 - 1 := by
          have hzle : m - z ≤ m - (m / 2 + 1) := Nat.sub_le_sub_left hzk m
          have hk : m - (m / 2 + 1) = m / 2 - 1 := even_k_sub m heven hm
          omega
        have hnle : n + 1 ≤ m - z := hn
        have : n + 1 ≤ m / 2 - 1 := Nat.le_trans hnle hmz
        have hhalf : m / 2 - 1 < m / 2 + 1 := by
          have : 1 ≤ m / 2 := by
            have : 2 ≤ m := by omega
            have hdiv := Nat.div_le_div_right (c := 2) this
            simpa using hdiv
          omega
        exact Nat.lt_of_le_of_lt this hhalf
      have hzt : z + n < m := by omega
      let a := highState m y z n hy (by omega)
      have ha : a = { x := n, y := y, z := z + n, hx := by omega, hy := hy, hz := hzt } := by
        apply Vertex.ext
        · have hnlt : n < m := by omega
          simp [a, highState, Nat.mod_eq_of_lt hnlt]
        · simp [a, highState]
        · simp [a, highState, Nat.mod_eq_of_lt hzt]
      have hblock := high_hi_block m hm heven y z n hy hyk hzk ht hzt
      have hstep : iterate (next m hm) 3 a =
          highState m y z (n + 1) hy (by omega) := by
        -- unfold three next steps via the block lemma
        change next m hm (next m hm (next m hm a)) = _
        rw [ha]
        rw [hblock]
        apply Vertex.ext
        · have : n + 1 < m := by omega
          simp [highState, Nat.mod_eq_of_lt this]
        · simp [highState]
        · simp [highState]
          rw [Nat.add_assoc]
      have hadd : iterate (next m hm) (3 * (n + 1)) v0 =
          iterate (next m hm) 3 (iterate (next m hm) (3 * n) v0) := by
        have := iterate_add (next m hm) (3 * n) 3 v0
        -- iterate_add : iterate (a+b) = iterate b (iterate a)
        simpa [Nat.mul_succ, Nat.add_comm] using this
      rw [hadd, hprev, hstep]
  have hwrap := hblocks (m - z) (by omega)
  -- (m-z, y, 0) saves twice to (0, m-z, y)
  let w0 := highState m y z (m - z) hy (by omega)
  have hw0z : w0.z = 0 := by
    simp [w0, highState, Nat.add_sub_of_le (Nat.le_of_lt hz), Nat.mod_self]
  have hsave0 : bump m w0.y w0.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ w0.z = 1 ∧ m / 2 + 2 ≤ w0.y) := by
      intro h; omega
    have hex0 : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ 0 = 1 ∧ m / 2 + 2 ≤ y) := by
      intro h; omega
    have hb : bump m y 0 = false := save_high_low m y 0 hyk (by omega) hex0
    change bump m y w0.z = false
    rw [hw0z]
    exact hb
  let w1 : Vertex m :=
    { x := y, y := 0, z := m - z, hx := hy, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have hw1 : next m hm w0 = w1 := by
    apply Vertex.ext
    · simp [next_x, w0, w1, highState]
    · simp [next_y, w0, w1, hw0z]
    · have hzsave := next_z_save m hm w0 hsave0
      change (next m hm w0).z = m - z
      rw [hzsave]
      have : m - z < m := by omega
      simp [w0, highState, Nat.mod_eq_of_lt this]
  have hsave1 : bump m w1.y w1.z = false := by
    simpa [w1] using save_zero_nonzero m (m - z) (by omega)
  let w2 := sectionPoint m (m - z) y (by omega) hy hm
  have hw2 : next m hm w1 = w2 := by
    apply Vertex.ext
    · simp [next_x, w1, w2, sectionPoint]
    · simp [next_y, w1, w2, sectionPoint]
    · have := next_z_save m hm w1 hsave1
      simp [this, w1, w2, sectionPoint]
  let nret := 3 * (m - z) + 2
  have hhit : iterate (next m hm) nret v0 = w2 := by
    have hsplit : nret = 3 * (m - z) + 2 := by omega
    rw [hsplit, iterate_add, hwrap]
    change next m hm (next m hm w0) = w2
    rw [hw1, hw2]
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    by_cases hlast : 3 * (m - z) ≤ j
    · have hj : j = 3 * (m - z) ∨ j = 3 * (m - z) + 1 := by omega
      rcases hj with hj | hj
      · subst hj
        rw [hwrap]
        have : m - z < m := by omega
        simp [highState, Nat.mod_eq_of_lt this]
        omega
      · subst hj
        have hstep : iterate (next m hm) (3 * (m - z) + 1) v0 = w1 := by
          rw [iterate_add, hwrap]
          exact hw1
        rw [hstep]
        simp [w1]
        omega
    · have hjlt : j < 3 * (m - z) := by omega
      let q := j / 3
      let r := j % 3
      have hq : q < m - z := by
        have : j < 3 * (m - z) := hjlt
        exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using this)
      have hbase := hblocks q (by omega)
      have hsplit : j = 3 * q + r := (Nat.div_add_mod j 3).symm ▸ by
        simp [q, r, Nat.mul_comm]
      -- use division identity directly
      have hsplit' : 3 * q + r = j := by
        simp [q, r, Nat.mul_comm, Nat.div_add_mod]
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
        have : r < 3 := Nat.mod_lt _ (by omega)
        omega
      rcases hr with hr | hr | hr
      · have hjq : j = 3 * q := by omega
        rw [hjq, hbase]
        have hqlt : q < m := by omega
        simp [highState, Nat.mod_eq_of_lt hqlt]
        omega
      · have hjq : j = 3 * q + 1 := by omega
        rw [hjq, iterate_add, hbase]
        change (next m hm (highState m y z q hy (by omega))).x ≠ 0
        rw [next_x]
        simp [highState]
        omega
      · have hjq : j = 3 * q + 2 := by omega
        rw [hjq, iterate_add, hbase]
        change (next m hm (next m hm (highState m y z q hy (by omega)))).x ≠ 0
        rw [next_x, next_y]
        have hzq : z + q < m := by omega
        simp [highState, Nat.mod_eq_of_lt hzq]
        omega
  unfold firstReturn
  have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by
    simp [nret]
    omega
  exact firstReturnAux_eq m hm _ nret v0 w2 (by omega) hnle hhit (by simp [w2, sectionPoint]) hmin

theorem bump_last_column (m y : Nat) (hm : m > 1) (hm4 : 4 ≤ m) (hy1 : 1 ≤ y) :
    bump m y (m - 1) = true := by
  have hsave : ¬ ((y ≥ m / 2 + 1 && m - 1 < m / 2 + 1) || (y == 0 && m - 1 != 0) ||
      (m - 1 == 1 && y ≥ 2)) = true := by
    intro h
    simp at h
    rcases h with (h | h) | h
    · omega
    · omega
    · omega
  have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m - 1 = 1 ∧ m / 2 + 1 + 1 ≤ y) := by
    intro h; omega
  unfold bump
  have hfalse : ((y ≥ m / 2 + 1 && m - 1 < m / 2 + 1) || (y == 0 && m - 1 != 0) ||
      (m - 1 == 1 && y ≥ 2)) = false := by
    cases h : ((y ≥ m / 2 + 1 && m - 1 < m / 2 + 1) || (y == 0 && m - 1 != 0) ||
      (m - 1 == 1 && y ≥ 2))
    · rfl
    · exact False.elim (hsave h)
  simp [hfalse]

/-- Even last column, rows `1 ≤ y < k`: five-step return to `(2, y)`. -/
theorem return_even_lastcol_low (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y : Nat) (hy : y < m) (hy1 : 1 ≤ y) (hyk : y < m / 2 + 1) :
    firstReturn m hm y (m - 1) hy (by omega)
      = sectionPoint m 2 y (by omega) hy hm := by
  let v0 := sectionPoint m y (m - 1) hy (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_last_column m y hm hm4 hy1
  let v1 : Vertex m :=
    { x := y, y := m - 1, z := 1, hx := hy, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz]
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ m - 1) := by
      intro h; omega
    simpa [v1] using save_z_one m (m - 1) (by omega) hex
  let v2 : Vertex m :=
    { x := m - 1, y := 1, z := y, hx := by omega, hy := by omega, hz := hy }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have := next_z_save m hm v1 hb1
      simp [this, v1, v2]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m y hm
  let v3 : Vertex m :=
    { x := 1, y := y, z := 0, hx := by omega, hy := hy, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3]
    · simp [next_y, v2, v3]
    · have hz := next_z_bump m hm v2 hb2
      change (next m hm v2).z = 0
      rw [hz]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [v2, this, Nat.mod_self]
  have hb3 : bump m v3.y v3.z = true := by
    simpa [v3] using bump_y_zero m y hy1 hyk
  let v4 : Vertex m :=
    { x := y, y := 0, z := 2, hx := hy, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have h4 : next m hm v3 = v4 := by
    apply Vertex.ext
    · simp [next_x, v3, v4]
    · simp [next_y, v3, v4]
    · have := next_z_bump m hm v3 hb3
      simp [this, v3, v4, Nat.mod_eq_of_lt (show 2 < m by omega)]
  have hb4 : bump m v4.y v4.z = false := by
    simpa [v4] using save_zero_nonzero m 2 (by omega)
  let v5 := sectionPoint m 2 y (by omega) hy hm
  have h5 : next m hm v4 = v5 := by
    apply Vertex.ext
    · simp [next_x, v4, v5, sectionPoint]
    · simp [next_y, v4, v5, sectionPoint]
    · have := next_z_save m hm v4 hb4
      simp [this, v4, v5, sectionPoint]
  have hhit : iterate (next m hm) 5 v0 = v5 := by
    simp [iterate, h1, h2, h3, h4, h5]
  have hmin : ∀ j, 1 ≤ j → j < 5 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with h | h | h | h
    · subst h; simp [iterate, h1, v1]; omega
    · subst h; simp [iterate, h1, h2, v2]; omega
    · subst h; simp [iterate, h1, h2, h3, v3]
    · subst h; simp [iterate, h1, h2, h3, h4, v4]; omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 5 v0 v5 (by omega) (by omega) hhit (by simp [v5, sectionPoint]) hmin

/-- Even last row, columns `1 ≤ z < k`: three-step return to `(0, z+1)`. -/
theorem return_even_last_row_low (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z : Nat) (hz : z < m) (hz1 : 1 ≤ z) (hzk : z < m / 2 + 1) :
    firstReturn m hm (m - 1) z (by omega) hz
      = sectionPoint m 0 (z + 1) (Nat.lt_trans Nat.zero_lt_one hm) (by omega) hm := by
  let v0 := sectionPoint m (m - 1) z (by omega) hz hm
  have hb0 : bump m v0.y v0.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ z = 1 ∧ m / 2 + 2 ≤ m - 1) := by
      intro h; omega
    simpa [v0, sectionPoint] using save_high_low m (m - 1) z (by omega) hzk hex
  let v1 : Vertex m :=
    { x := m - 1, y := z, z := 0
      hx := by omega, hy := hz, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hzsave := next_z_save m hm v0 hb0
      change (next m hm v0).z = 0
      rw [hzsave]
      simp [v0, sectionPoint]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_y_zero m z hz1 hzk
  let v2 : Vertex m :=
    { x := z, y := 0, z := 0
      hx := hz, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_bump m hm v1 hb1
      change (next m hm v1).z = 0
      rw [hz']
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [v1, this, Nat.mod_self]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_zero_zero m hm
  let v3 := sectionPoint m 0 (z + 1) (Nat.lt_trans Nat.zero_lt_one hm) (by omega) hm
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3, sectionPoint]
    · simp [next_y, v2, v3, sectionPoint]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = z + 1
      rw [hz']
      simp [v2, Nat.mod_eq_of_lt (show z + 1 < m by omega)]
  have hhit : iterate (next m hm) 3 v0 = v3 := by simp [iterate, h1, h2, h3]
  have hmin : ∀ j, 1 ≤ j → j < 3 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 := by omega
    rcases this with h | h
    · subst h; simp [iterate, h1, v1]; omega
    · subst h; simp [iterate, h1, h2, v2]; omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 3 v0 v3 (by omega) (by omega) hhit (by simp [v3, sectionPoint]) hmin

/-- Even row `y = 1`, last column: five-step return to `(2, 1)`. -/
theorem return_even_y1_last (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m) :
    firstReturn m hm 1 (m - 1) (by omega) (by omega)
      = sectionPoint m 2 1 (by omega) (by omega) hm := by
  let v0 := sectionPoint m 1 (m - 1) (by omega) (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_of_y_one m (m - 1) hm
  let v1 : Vertex m :=
    { x := 1, y := m - 1, z := 1, hx := by omega, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz]
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ m - 1) := by intro h; omega
    simpa [v1] using save_z_one m (m - 1) (by omega) hex
  let v2 : Vertex m :=
    { x := m - 1, y := 1, z := 1, hx := by omega, hy := by omega, hz := by omega }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have := next_z_save m hm v1 hb1
      simp [this, v1, v2]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m 1 hm
  let v3 : Vertex m :=
    { x := 1, y := 1, z := 0, hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3]
    · simp [next_y, v2, v3]
    · have hz := next_z_bump m hm v2 hb2
      change (next m hm v2).z = 0
      rw [hz]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [v2, this, Nat.mod_self]
  have hb3 : bump m v3.y v3.z = true := by
    simpa [v3] using bump_of_y_one m 0 hm
  let v4 : Vertex m :=
    { x := 1, y := 0, z := 2, hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have h4 : next m hm v3 = v4 := by
    apply Vertex.ext
    · simp [next_x, v3, v4]
    · simp [next_y, v3, v4]
    · have hz := next_z_bump m hm v3 hb3
      change (next m hm v3).z = 2
      rw [hz]
      simp [v3, Nat.mod_eq_of_lt (show 2 < m by omega)]
  have hb4 : bump m v4.y v4.z = false := by
    simpa [v4] using save_zero_nonzero m 2 (by omega)
  let v5 := sectionPoint m 2 1 (by omega) (by omega) hm
  have h5 : next m hm v4 = v5 := by
    apply Vertex.ext
    · simp [next_x, v4, v5, sectionPoint]
    · simp [next_y, v4, v5, sectionPoint]
    · have := next_z_save m hm v4 hb4
      simp [this, v4, v5, sectionPoint]
  have hhit : iterate (next m hm) 5 v0 = v5 := by simp [iterate, h1, h2, h3, h4, h5]
  have hmin : ∀ j, 1 ≤ j → j < 5 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with h | h | h | h
    · subst h; simp [iterate, h1, v1]
    · subst h; simp [iterate, h1, h2, v2]; omega
    · subst h; simp [iterate, h1, h2, h3, v3]
    · subst h; simp [iterate, h1, h2, h3, h4, v4]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 5 v0 v5 (by omega) (by omega) hhit (by simp [v5, sectionPoint]) hmin

end KnuthEx225



