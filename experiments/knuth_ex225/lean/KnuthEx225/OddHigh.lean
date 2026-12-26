/-
  Odd high-row returns for `m ≥ 11`.
-/
import KnuthEx225.OddReturn
import KnuthEx225.EvenLoop

namespace KnuthEx225

theorem save_col1_le_k (m y : Nat) (hm11 : 11 ≤ m) (hy2 : 2 ≤ y) (hyk : y ≤ m / 2 + 1) :
    bump m y 1 = false := by
  have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ y) := by
    intro h
    omega
  exact save_z_one m y hy2 hex

theorem save_high_zero (m y : Nat) (hyk : m / 2 + 1 ≤ y) :
    bump m y 0 = false := by
  have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ (0 : Nat) = 1 ∧ m / 2 + 2 ≤ y) := by
    intro h
    omega
  exact save_high_low m y 0 hyk (by omega) hex

/-- Five-step return from a high row on the last column. -/
theorem return_odd_high_lastcol (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy : y < m) (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) :
    firstReturn m hm y (m - 1) hy (by omega)
      = sectionPoint m 1 (y + 1) (by omega) hylast hm := by
  let v0 := sectionPoint m y (m - 1) hy (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_high_high m y (m - 1) hm (by omega) (by omega)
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
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_odd_col1 m (m - 1) hodd (by omega) (by omega)
  let v2 : Vertex m :=
    { x := m - 1, y := 1, z := y + 1, hx := by omega, hy := by omega, hz := hylast }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz := next_z_bump m hm v1 hb1
      change (next m hm v1).z = y + 1
      rw [hz]
      simp [v1, Nat.mod_eq_of_lt hylast]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m (y + 1) hm
  let v3 : Vertex m :=
    { x := 1, y := y + 1, z := 0
      hx := by omega, hy := hylast, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3]
    · simp [next_y, v2, v3]
    · have hz := next_z_bump m hm v2 hb2
      change (next m hm v2).z = 0
      rw [hz]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [v2, this, Nat.mod_self]
  have hb3 : bump m v3.y v3.z = false := by
    simpa [v3] using save_high_zero m (y + 1) (by omega)
  let v4 : Vertex m :=
    { x := y + 1, y := 0, z := 1
      hx := hylast, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have h4 : next m hm v3 = v4 := by
    apply Vertex.ext
    · simp [next_x, v3, v4]
    · simp [next_y, v3, v4]
    · have hz := next_z_save m hm v3 hb3
      simp [hz, v3, v4]
  have hb4 : bump m v4.y v4.z = false := by
    simpa [v4] using save_zero_nonzero m 1 (by omega)
  let v5 := sectionPoint m 1 (y + 1) (by omega) hylast hm
  have h5 : next m hm v4 = v5 := by
    apply Vertex.ext
    · simp [next_x, v4, v5, sectionPoint]
    · simp [next_y, v4, v5, sectionPoint]
    · have hz := next_z_save m hm v4 hb4
      simp [hz, v4, v5, sectionPoint]
  have hhit : iterate (next m hm) 5 v0 = v5 := by
    simp [iterate, h1, h2, h3, h4, h5]
  have hmin : ∀ j, 1 ≤ j → j < 5 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with h | h | h | h
    · subst h; simp [iterate, h1, v1]; omega
    · subst h; simp [iterate, h1, h2, v2]; omega
    · subst h; simp [iterate, h1, h2, h3, v3]
    · subst h; simp [iterate, h1, h2, h3, h4, v4]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 5 v0 v5 (by omega) (by omega) hhit
    (by simp [v5, sectionPoint]) hmin

def oddHiState (m y z s : Nat) (hs : s < m) (hy1 : y + 1 < m) (hzs : z + s < m) : Vertex m :=
  { x := s, y := y + 1, z := z + s, hx := hs, hy := hy1, hz := hzs }

theorem odd_hi_open (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    iterate (next m hm) 3 (sectionPoint m y z hy hz hm) =
      oddHiState m y z 1 (by omega) hylast (by omega) := by
  let v0 := sectionPoint m y z hy hz hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_high_high m y z hm hyk (by omega)
  let v1 : Vertex m :=
    { x := y, y := z, z := 1, hx := hy, hy := hz, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_odd_col1 m z hodd (by omega) hzk
  let v2 : Vertex m :=
    { x := z, y := 1, z := y + 1, hx := hz, hy := by omega, hz := hylast }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_bump m hm v1 hb1
      change (next m hm v1).z = y + 1
      rw [hz']
      simp [v1, Nat.mod_eq_of_lt hylast]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m (y + 1) hm
  have h3 : next m hm v2 = oddHiState m y z 1 (by omega) hylast (by omega) := by
    apply Vertex.ext
    · simp [next_x, v2, oddHiState]
    · simp [next_y, v2, oddHiState]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = z + 1
      rw [hz']
      simp [v2, Nat.mod_eq_of_lt hzlast]
  change next m hm (next m hm (next m hm v0)) = _
  rw [h1, h2, h3]

theorem odd_hi_block (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y z s : Nat) (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m)
    (hzk : m / 2 + 2 ≤ z) (hs : 1 ≤ s) (hs' : s + 1 < m)
    (hzs : z + s + 1 < m) (hsk : s + 1 < m / 2 + 1) :
    next m hm (next m hm (next m hm
      (oddHiState m y z s (by omega) hylast (by omega)))) =
      oddHiState m y z (s + 1) hs' hylast hzs := by
  let a := oddHiState m y z s (by omega) hylast (by omega)
  have hb0 : bump m a.y a.z = true := by
    -- column y+1 ≥ k+1 ≥ k, third z+s ≥ k+2 > k
    simpa [a, oddHiState] using bump_high_high m (y + 1) (z + s) hm (by omega) (by omega)
  let b : Vertex m :=
    { x := y + 1, y := z + s, z := s + 1
      hx := hylast, hy := by omega, hz := hs' }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddHiState]
    · simp [next_y, a, b, oddHiState]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = s + 1
      rw [hz']
      simp [a, oddHiState, Nat.mod_eq_of_lt hs']
  have hb1 : bump m b.y b.z = false := by
    -- suffix (z+s, s+1): z+s ≥ k+2 ≥ k and s+1 ≤ m-z < k? 
    -- s+1 ≤ m-z-1 + 1 = m-z. z ≥ k+1 so m-z ≤ m-k-1 = h-1 < k.
    have hcol : m / 2 + 1 ≤ z + s := by omega
    have hlow : s + 1 < m / 2 + 1 := hsk
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ s + 1 = 1 ∧ m / 2 + 2 ≤ z + s) := by
      intro h
      omega
    simpa [b] using save_high_low m (z + s) (s + 1) hcol hlow hex
  let c : Vertex m :=
    { x := z + s, y := s + 1, z := y + 1
      hx := by omega, hy := hs', hz := hylast }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    -- suffix (s+1, y+1): y+1 ≠ 1, and s+1 may be < k
    have hy1 : y + 1 ≠ 1 := by omega
    have hs1 : s + 1 ≠ 0 := by omega
    by_cases hsk : s + 1 < m / 2 + 1
    · simpa [c] using bump_of_low_row m (s + 1) (y + 1) hsk hs1 (by omega)
    · have : m / 2 + 1 ≤ s + 1 := by omega
      simpa [c] using bump_high_high m (s + 1) (y + 1) hm this (by omega)
  have hcd : next m hm c = oddHiState m y z (s + 1) hs' hylast hzs := by
    apply Vertex.ext
    · simp [next_x, c, oddHiState]
    · simp [next_y, c, oddHiState]
    · have hz' := next_z_bump m hm c hb2
      have hx : c.x = z + s := rfl
      rw [hz', hx]
      have hmod : (z + s + 1) % m = z + s + 1 := Nat.mod_eq_of_lt hzs
      rw [hmod]
      simp [oddHiState]
      omega
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

theorem odd_hi_iterate (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y z n : Nat) (hy : y < m) (hz : z < m)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m)
    (hn1 : 1 ≤ n) (hn : n ≤ m - z - 1) :
    iterate (next m hm) (3 * n) (sectionPoint m y z hy hz hm) =
      oddHiState m y z n (by omega) hylast (by omega) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simpa using odd_hi_open m hm hodd hm11 y z hy hz hyk hylast hzk hzlast
    · have hn1' : 1 ≤ n := by omega
      have hn' : n ≤ m - z - 1 := by omega
      have hprev := ih hn1' hn'
      have hsk : n + 1 < m / 2 + 1 := by
        -- n+1 ≤ m-z-1 and z ≥ k+1, so n+1 ≤ m-k-2 = h-2 < k
        omega
      have hblock := odd_hi_block m hm hm11 y z n hyk hylast hzk (by omega) (by omega) (by omega) hsk
      have hadd :
          iterate (next m hm) (3 * (n + 1)) (sectionPoint m y z hy hz hm) =
            iterate (next m hm) 3
              (iterate (next m hm) (3 * n) (sectionPoint m y z hy hz hm)) := by
        have := iterate_add (next m hm) (3 * n) 3 (sectionPoint m y z hy hz hm)
        simpa [Nat.mul_succ, Nat.add_comm] using this
      rw [hadd, hprev]
      exact hblock

theorem odd_hi_wrap (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y z : Nat) (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    let s := m - z - 1
    next m hm (next m hm (next m hm
      (oddHiState m y z s (by omega) hylast (by omega)))) =
      { x := m - z, y := y + 1, z := 0
        hx := by omega, hy := hylast, hz := Nat.lt_trans Nat.zero_lt_one hm } := by
  let s := m - z - 1
  let a := oddHiState m y z s (by omega) hylast (by omega)
  have hthird : z + s = m - 1 := by omega
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y + 1 := rfl
    have hz' : a.z = m - 1 := by simp [a, oddHiState, hthird]
    rw [hy', hz']
    exact bump_high_high m (y + 1) (m - 1) hm (by omega) (by omega)
  let b : Vertex m :=
    { x := y + 1, y := m - 1, z := m - z
      hx := hylast, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddHiState]
    · simp [next_y, a, b, oddHiState, hthird]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = m - z
      rw [hz']
      have hx : a.x = s := rfl
      rw [hx]
      have : s + 1 = m - z := by omega
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = false := by
    have hlow : m - z < m / 2 + 1 := by omega
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m - z = 1 ∧ m / 2 + 2 ≤ m - 1) := by
      intro h; omega
    simpa [b] using save_high_low m (m - 1) (m - z) (by omega) hlow hex
  let c : Vertex m :=
    { x := m - 1, y := m - z, z := y + 1
      hx := by omega, hy := by omega, hz := hylast }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    have hlow : m - z < m / 2 + 1 := by omega
    simpa [c] using bump_of_low_row m (m - z) (y + 1) hlow (by omega) (by omega)
  let d : Vertex m :=
    { x := m - z, y := y + 1, z := 0
      hx := by omega, hy := hylast, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hcd : next m hm c = d := by
    apply Vertex.ext
    · simp [next_x, c, d]
    · simp [next_y, c, d]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = 0
      rw [hz']
      have hx : c.x = m - 1 := rfl
      rw [hx]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [this, Nat.mod_self]
  change next m hm (next m hm (next m hm a)) = d
  rw [hab, hbc, hcd]

theorem return_odd_high_hi (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    firstReturn m hm y z hy hz =
      sectionPoint m (m - z) (y + 1) (by omega) hylast hm := by
  let v0 := sectionPoint m y z hy hz hm
  let n := m - z - 1
  have hn1 : 1 ≤ n := by omega
  have hiter := odd_hi_iterate m hm hodd hm11 y z n hy hz hyk hylast hzk hzlast hn1 (by omega)
  have hwrap := odd_hi_wrap m hm hm11 y z hyk hylast hzk hzlast
  let vlast : Vertex m :=
    { x := m - z, y := y + 1, z := 0
      hx := by omega, hy := hylast, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hto : iterate (next m hm) (3 * n + 3) v0 = vlast := by
    have hadd := iterate_add (next m hm) (3 * n) 3 v0
    rw [hadd, hiter]
    exact hwrap
  have hbL : bump m vlast.y vlast.z = false := by
    simpa [vlast] using save_high_zero m (y + 1) (by omega)
  let vtail : Vertex m :=
    { x := y + 1, y := 0, z := m - z
      hx := hylast, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have htail1 : next m hm vlast = vtail := by
    apply Vertex.ext
    · simp [next_x, vlast, vtail]
    · simp [next_y, vlast, vtail]
    · have hz' := next_z_save m hm vlast hbL
      simp [hz', vlast, vtail]
  have hbT : bump m vtail.y vtail.z = false := by
    simpa [vtail] using save_zero_nonzero m (m - z) (by omega)
  let target := sectionPoint m (m - z) (y + 1) (by omega) hylast hm
  have htail2 : next m hm vtail = target := by
    apply Vertex.ext
    · simp [next_x, vtail, target, sectionPoint]
    · simp [next_y, vtail, target, sectionPoint]
    · have hz' := next_z_save m hm vtail hbT
      simp [hz', vtail, target, sectionPoint]
  have hhit : iterate (next m hm) (3 * n + 5) v0 = target := by
    have h1 := iterate_add (next m hm) (3 * n + 3) 1 v0
    have h2 := iterate_add (next m hm) (3 * n + 4) 1 v0
    -- compute step by step
    have hs : 3 * n + 5 = (3 * n + 3) + 2 := by omega
    rw [hs, iterate_add, hto]
    change next m hm (next m hm vlast) = target
    rw [htail1, htail2]
  have hmin : ∀ j, 1 ≤ j → j < 3 * n + 5 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    by_cases hsmall : j ≤ 3 * n
    · let q := j / 3
      let r := j % 3
      have hq : q ≤ n := by omega
      by_cases hq0 : q = 0
      · have hj12 : j = 1 ∨ j = 2 := by omega
        rcases hj12 with hj | hj
        · rw [hj]
          have hb0 : bump m v0.y v0.z = true := by
            simpa [v0, sectionPoint] using bump_high_high m y z hm hyk (by omega)
          have h1 : (next m hm v0).x = y := by simp [next_x, v0, sectionPoint]
          simp [iterate, h1]
          omega
        · rw [hj]
          have hb0 : bump m v0.y v0.z = true := by
            simpa [v0, sectionPoint] using bump_high_high m y z hm hyk (by omega)
          let v1 : Vertex m := { x := y, y := z, z := 1, hx := hy, hy := hz, hz := by omega }
          have h1 : next m hm v0 = v1 := by
            apply Vertex.ext
            · simp [next_x, v0, v1, sectionPoint]
            · simp [next_y, v0, v1, sectionPoint]
            · have hz' := next_z_bump m hm v0 hb0
              change (next m hm v0).z = 1
              rw [hz']
              simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
          have hx2 : (next m hm v1).x = z := by simp [next_x, v1]
          simp [iterate, h1, hx2]
          omega
      · have hq1 : 1 ≤ q := by omega
        have hstate := odd_hi_iterate m hm hodd hm11 y z q hy hz hyk hylast hzk hzlast hq1 (by omega)
        by_cases hr0 : r = 0
        · have hjq : j = 3 * q := by omega
          rw [hjq, hstate]
          simp [oddHiState]
          omega
        · by_cases hr1 : r = 1
          · have hjq : j = 3 * q + 1 := by omega
            have hstep : iterate (next m hm) (3 * q + 1) v0 =
                next m hm (iterate (next m hm) (3 * q) v0) :=
              iterate_succ (next m hm) (3 * q) v0
            rw [hjq, hstep, hstate]
            simp [next_x, oddHiState]
          · have hjq : j = 3 * q + 2 := by omega
            have hstep : iterate (next m hm) (3 * q + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * q) v0)) := by
              have hA := iterate_succ (next m hm) (3 * q + 1) v0
              have hB := iterate_succ (next m hm) (3 * q) v0
              simpa [hB] using hA
            rw [hjq, hstep, hstate]
            simp [next_x, next_y, oddHiState]
            omega
    · have hj : j = 3 * n + 1 ∨ j = 3 * n + 2 ∨ j = 3 * n + 3 ∨ j = 3 * n + 4 := by omega
      have hstate := odd_hi_iterate m hm hodd hm11 y z n hy hz hyk hylast hzk hzlast hn1 (by omega)
      rcases hj with hj | hj | hj | hj
      · rw [hj]
        have hstep : iterate (next m hm) (3 * n + 1) v0 =
            next m hm (iterate (next m hm) (3 * n) v0) :=
          iterate_succ (next m hm) (3 * n) v0
        rw [hstep, hstate]
        simp [next_x, oddHiState]
      · rw [hj]
        have hstep : iterate (next m hm) (3 * n + 2) v0 =
            next m hm (next m hm (iterate (next m hm) (3 * n) v0)) := by
          have hA := iterate_succ (next m hm) (3 * n + 1) v0
          have hB := iterate_succ (next m hm) (3 * n) v0
          simpa [hB] using hA
        rw [hstep, hstate]
        simp [next_x, next_y, oddHiState]
        omega
      · rw [hj, hto]
        simp [vlast]
        omega
      · rw [hj]
        have hstep : iterate (next m hm) (3 * n + 4) v0 =
            next m hm (iterate (next m hm) (3 * n + 3) v0) :=
          iterate_succ (next m hm) (3 * n + 3) v0
        rw [hstep, hto, htail1]
        simp [vtail]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ (3 * n + 5) v0 target (by omega) (by omega) hhit
    (by simp [target, sectionPoint]) hmin

end KnuthEx225


