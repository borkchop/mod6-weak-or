/-
  Odd middle-row returns on columns `k + 1 ≤ z ≤ m - 2`.
-/
import KnuthEx225.OddShort

namespace KnuthEx225

def oddMidHiState (m y z s : Nat) (hs : s < m) (hy1 : y + 1 < m) (hzs : z + s < m) : Vertex m :=
  { x := s, y := y + 1, z := z + s, hx := hs, hy := hy1, hz := hzs }

theorem odd_midhi_open (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hy1 : 1 ≤ y) (hyk : y ≤ m / 2 - 1)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    iterate (next m hm) 3 (sectionPoint m y z hy hz hm) =
      oddMidHiState m y z 1 (by omega) (by omega) (by omega) := by
  let v0 := sectionPoint m y z hy hz hm
  have hb0 : bump m v0.y v0.z = true := by
    have hy' : v0.y = y := rfl
    have hz' : v0.z = z := rfl
    rw [hy', hz']
    by_cases h1 : y = 1
    · subst h1; exact bump_of_y_one m z hm
    · exact bump_of_low_row m y z (by omega) (by omega) (by omega)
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
    { x := z, y := 1, z := y + 1, hx := hz, hy := by omega, hz := by omega }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_bump m hm v1 hb1
      change (next m hm v1).z = y + 1
      rw [hz']
      have hx : v1.x = y := rfl
      rw [hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m (y + 1) hm
  have h3 : next m hm v2 = oddMidHiState m y z 1 (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, v2, oddMidHiState]
    · simp [next_y, v2, oddMidHiState]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = z + 1
      rw [hz']
      have hx : v2.x = z := rfl
      rw [hx]
      exact Nat.mod_eq_of_lt hzlast
  change next m hm (next m hm (next m hm v0)) = _
  rw [h1, h2, h3]

theorem odd_midhi_block (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y z s : Nat) (hy1 : 1 ≤ y) (hyk : y ≤ m / 2 - 1)
    (hzk : m / 2 + 2 ≤ z) (hs : 1 ≤ s) (hs' : s + 1 < m)
    (hzs : z + s + 1 < m) (hsk : s + 1 < m / 2 + 1) :
    next m hm (next m hm (next m hm
      (oddMidHiState m y z s (by omega) (by omega) (by omega)))) =
      oddMidHiState m y z (s + 1) hs' (by omega) hzs := by
  let a := oddMidHiState m y z s (by omega) (by omega) (by omega)
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y + 1 := rfl
    have hz' : a.z = z + s := rfl
    rw [hy', hz']
    -- y+1 ≤ k-1 < k, so the row is still low
    exact bump_of_low_row m (y + 1) (z + s) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := y + 1, y := z + s, z := s + 1
      hx := by omega, hy := by omega, hz := hs' }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddMidHiState]
    · simp [next_y, a, b, oddMidHiState]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = s := rfl
      rw [hz', hx, Nat.mod_eq_of_lt hs']
  have hb1 : bump m b.y b.z = false := by
    have hcol : m / 2 + 1 ≤ z + s := by omega
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ s + 1 = 1 ∧ m / 2 + 2 ≤ z + s) := by
      intro h; omega
    simpa [b] using save_high_low m (z + s) (s + 1) hcol hsk hex
  let c : Vertex m :=
    { x := z + s, y := s + 1, z := y + 1
      hx := by omega, hy := hs', hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    have hs1 : s + 1 ≠ 0 := by omega
    have hy' : y + 1 ≠ 1 := by omega
    simpa [c] using bump_of_low_row m (s + 1) (y + 1) hsk hs1 hy'
  have hcd : next m hm c = oddMidHiState m y z (s + 1) hs' (by omega) hzs := by
    apply Vertex.ext
    · simp [next_x, c, oddMidHiState]
    · simp [next_y, c, oddMidHiState]
    · have hz' := next_z_bump m hm c hb2
      have hx : c.x = z + s := rfl
      rw [hz', hx]
      have hmod : (z + s + 1) % m = z + s + 1 := Nat.mod_eq_of_lt hzs
      rw [hmod]
      simp [oddMidHiState]
      omega
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

theorem odd_midhi_iterate (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y z n : Nat) (hy : y < m) (hz : z < m)
    (hy1 : 1 ≤ y) (hyk : y ≤ m / 2 - 1)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m)
    (hn1 : 1 ≤ n) (hn : n ≤ m - z - 1) :
    iterate (next m hm) (3 * n) (sectionPoint m y z hy hz hm) =
      oddMidHiState m y z n (by omega) (by omega) (by omega) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simpa using odd_midhi_open m hm hodd hm11 y z hy hz hy1 hyk hzk hzlast
    · have hprev := ih (by omega) (by omega)
      have hsk : n + 1 < m / 2 + 1 := by omega
      have hblock := odd_midhi_block m hm hm11 y z n hy1 hyk hzk (by omega) (by omega) (by omega) hsk
      have hadd :
          iterate (next m hm) (3 * (n + 1)) (sectionPoint m y z hy hz hm) =
            iterate (next m hm) 3
              (iterate (next m hm) (3 * n) (sectionPoint m y z hy hz hm)) := by
        have := iterate_add (next m hm) (3 * n) 3 (sectionPoint m y z hy hz hm)
        simpa [Nat.mul_succ, Nat.add_comm] using this
      rw [hadd, hprev]
      exact hblock

theorem odd_midhi_wrap (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y z : Nat) (hy1 : 1 ≤ y) (hyk : y ≤ m / 2 - 1)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    let s := m - z - 1
    next m hm (next m hm (next m hm
      (oddMidHiState m y z s (by omega) (by omega) (by omega)))) =
      { x := m - z, y := y + 1, z := 0
        hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm } := by
  let s := m - z - 1
  let a := oddMidHiState m y z s (by omega) (by omega) (by omega)
  have hthird : z + s = m - 1 := by omega
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y + 1 := rfl
    have hz' : a.z = m - 1 := by simp [a, oddMidHiState, hthird]
    rw [hy', hz']
    exact bump_of_low_row m (y + 1) (m - 1) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := y + 1, y := m - 1, z := m - z
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddMidHiState]
    · simp [next_y, a, b, oddMidHiState, hthird]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = s := rfl
      rw [hz', hx]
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
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    have hlow : m - z < m / 2 + 1 := by omega
    have hy' : y + 1 ≠ 1 := by omega
    simpa [c] using bump_of_low_row m (m - z) (y + 1) hlow (by omega) hy'
  let d : Vertex m :=
    { x := m - z, y := y + 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hcd : next m hm c = d := by
    apply Vertex.ext
    · simp [next_x, c, d]
    · simp [next_y, c, d]
    · have hz' := next_z_bump m hm c hb2
      have hx : c.x = m - 1 := rfl
      rw [hz', hx]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [this, Nat.mod_self, d]
  change next m hm (next m hm (next m hm a)) = d
  rw [hab, hbc, hcd]

/-- Middle rows `1 ≤ y ≤ k - 2` on columns `k + 1 ≤ z ≤ m - 2`. -/
theorem return_odd_mid_hi (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hy1 : 1 ≤ y) (hyk : y ≤ m / 2 - 1)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    firstReturn m hm y z hy hz =
      sectionPoint m (m - z + 1) (y + 1) (by omega) (by omega) hm := by
  let v0 := sectionPoint m y z hy hz hm
  let n := m - z - 1
  have hn1 : 1 ≤ n := by omega
  have hiter := odd_midhi_iterate m hm hodd hm11 y z n hy hz hy1 hyk hzk hzlast hn1 (by omega)
  have hwrap := odd_midhi_wrap m hm hm11 y z hy1 hyk hzk hzlast
  let vlast : Vertex m :=
    { x := m - z, y := y + 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hto : iterate (next m hm) (3 * n + 3) v0 = vlast := by
    have hadd := iterate_add (next m hm) (3 * n) 3 v0
    rw [hadd, hiter]
    exact hwrap
  have hbL : bump m vlast.y vlast.z = true := by
    have hy' : vlast.y = y + 1 := rfl
    have hz' : vlast.z = 0 := rfl
    rw [hy', hz']
    exact bump_of_low_row m (y + 1) 0 (by omega) (by omega) (by omega)
  let vtail : Vertex m :=
    { x := y + 1, y := 0, z := m - z + 1
      hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have htail1 : next m hm vlast = vtail := by
    apply Vertex.ext
    · simp [next_x, vlast, vtail]
    · simp [next_y, vlast, vtail]
    · have hz' := next_z_bump m hm vlast hbL
      change (next m hm vlast).z = m - z + 1
      rw [hz']
      have hx : vlast.x = m - z := rfl
      rw [hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hbT : bump m vtail.y vtail.z = false := by
    simpa [vtail] using save_zero_nonzero m (m - z + 1) (by omega)
  let target := sectionPoint m (m - z + 1) (y + 1) (by omega) (by omega) hm
  have htail2 : next m hm vtail = target := by
    apply Vertex.ext
    · simp [next_x, vtail, target, sectionPoint]
    · simp [next_y, vtail, target, sectionPoint]
    · have hz' := next_z_save m hm vtail hbT
      simp [hz', vtail, target, sectionPoint]
  have hhit : iterate (next m hm) (3 * n + 5) v0 = target := by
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
          simp [iterate, next_x, v0, sectionPoint]
          omega
        · rw [hj]
          have hb0 : bump m v0.y v0.z = true := by
            have hy' : v0.y = y := rfl
            have hz' : v0.z = z := rfl
            rw [hy', hz']
            by_cases h1 : y = 1
            · subst h1; exact bump_of_y_one m z hm
            · exact bump_of_low_row m y z (by omega) (by omega) (by omega)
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
          have hx2 : (next m hm v1).x = z := by simp [next_x, v1]
          simp [iterate, h1, hx2]
          omega
      · have hq1 : 1 ≤ q := by omega
        have hstate := odd_midhi_iterate m hm hodd hm11 y z q hy hz hy1 hyk hzk hzlast hq1 (by omega)
        by_cases hr0 : r = 0
        · have hjq : j = 3 * q := by omega
          rw [hjq, hstate]
          simp [oddMidHiState]
          omega
        · by_cases hr1 : r = 1
          · have hjq : j = 3 * q + 1 := by omega
            have hstep : iterate (next m hm) (3 * q + 1) v0 =
                next m hm (iterate (next m hm) (3 * q) v0) :=
              iterate_succ (next m hm) (3 * q) v0
            rw [hjq, hstep, hstate]
            simp [next_x, oddMidHiState]
          · have hjq : j = 3 * q + 2 := by omega
            have hstep : iterate (next m hm) (3 * q + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * q) v0)) := by
              have hA := iterate_succ (next m hm) (3 * q + 1) v0
              have hB := iterate_succ (next m hm) (3 * q) v0
              simpa [hB] using hA
            rw [hjq, hstep, hstate]
            simp [next_x, next_y, oddMidHiState]
            omega
    · have hj : j = 3 * n + 1 ∨ j = 3 * n + 2 ∨ j = 3 * n + 3 ∨ j = 3 * n + 4 := by omega
      have hstate := odd_midhi_iterate m hm hodd hm11 y z n hy hz hy1 hyk hzk hzlast hn1 (by omega)
      rcases hj with hj | hj | hj | hj
      · rw [hj]
        have hstep : iterate (next m hm) (3 * n + 1) v0 =
            next m hm (iterate (next m hm) (3 * n) v0) :=
          iterate_succ (next m hm) (3 * n) v0
        rw [hstep, hstate]
        simp [next_x, oddMidHiState]
      · rw [hj]
        have hstep : iterate (next m hm) (3 * n + 2) v0 =
            next m hm (next m hm (iterate (next m hm) (3 * n) v0)) := by
          have hA := iterate_succ (next m hm) (3 * n + 1) v0
          have hB := iterate_succ (next m hm) (3 * n) v0
          simpa [hB] using hA
        rw [hstep, hstate]
        simp [next_x, next_y, oddMidHiState]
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
