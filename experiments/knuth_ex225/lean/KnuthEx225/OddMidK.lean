/-
  Odd middle-row return on column `k`.
-/
import KnuthEx225.OddMidHi

namespace KnuthEx225

def oddMidKState (m y s : Nat) (hs : s < m) (hy : y < m) (hks : m / 2 + 1 + s < m) : Vertex m :=
  { x := s, y := y, z := m / 2 + 1 + s, hx := hs, hy := hy, hz := hks }

theorem odd_midk_open (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    iterate (next m hm) 3 (sectionPoint m y (m / 2 + 1) hy (by omega) hm) =
      oddMidKState m y 1 (by omega) hy (by omega) := by
  let v0 := sectionPoint m y (m / 2 + 1) hy (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    have hy' : v0.y = y := rfl
    have hz' : v0.z = m / 2 + 1 := rfl
    rw [hy', hz']
    exact bump_of_low_row m y (m / 2 + 1) (by omega) (by omega) (by omega)
  let v1 : Vertex m :=
    { x := y, y := m / 2 + 1, z := 1, hx := hy, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = false := by
    simpa [v1] using save_col1_le_k m (m / 2 + 1) hm11 (by omega) (by omega)
  let v2 : Vertex m :=
    { x := m / 2 + 1, y := 1, z := y, hx := by omega, hy := by omega, hz := hy }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_save m hm v1 hb1
      simp [hz', v1, v2]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m y hm
  have h3 : next m hm v2 = oddMidKState m y 1 (by omega) hy (by omega) := by
    apply Vertex.ext
    · simp [next_x, v2, oddMidKState]
    · simp [next_y, v2, oddMidKState]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = m / 2 + 1 + 1
      rw [hz']
      have hx : v2.x = m / 2 + 1 := rfl
      rw [hx]
      exact Nat.mod_eq_of_lt (by omega)
  change next m hm (next m hm (next m hm v0)) = _
  rw [h1, h2, h3]

theorem odd_midk_block (m : Nat) (hm : m > 1)
    (y s : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2)
    (hs : 1 ≤ s) (hs' : s + 1 < m) (hks : m / 2 + 1 + s + 1 < m)
    (hsk : s + 1 < m / 2 + 1) :
    next m hm (next m hm (next m hm (oddMidKState m y s (by omega) hy (by omega)))) =
      oddMidKState m y (s + 1) hs' hy hks := by
  let a := oddMidKState m y s (by omega) hy (by omega)
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y := rfl
    have hz' : a.z = m / 2 + 1 + s := rfl
    rw [hy', hz']
    exact bump_of_low_row m y (m / 2 + 1 + s) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := y, y := m / 2 + 1 + s, z := s + 1
      hx := hy, hy := by omega, hz := hs' }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddMidKState]
    · simp [next_y, a, b, oddMidKState]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = s := rfl
      rw [hz', hx, Nat.mod_eq_of_lt hs']
  have hb1 : bump m b.y b.z = false := by
    have hcol : m / 2 + 1 ≤ m / 2 + 1 + s := by omega
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ s + 1 = 1 ∧ m / 2 + 2 ≤ m / 2 + 1 + s) := by
      intro h; omega
    simpa [b] using save_high_low m (m / 2 + 1 + s) (s + 1) hcol hsk hex
  let c : Vertex m :=
    { x := m / 2 + 1 + s, y := s + 1, z := y
      hx := by omega, hy := hs', hz := hy }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    have hs1 : s + 1 ≠ 0 := by omega
    have hy1 : y ≠ 1 := by omega
    simpa [c] using bump_of_low_row m (s + 1) y hsk hs1 hy1
  have hcd : next m hm c = oddMidKState m y (s + 1) hs' hy hks := by
    apply Vertex.ext
    · simp [next_x, c, oddMidKState]
    · simp [next_y, c, oddMidKState]
    · have hz' := next_z_bump m hm c hb2
      have hx : c.x = m / 2 + 1 + s := rfl
      rw [hz', hx]
      have hmod : (m / 2 + 1 + s + 1) % m = m / 2 + 1 + s + 1 := Nat.mod_eq_of_lt hks
      rw [hmod]
      simp [oddMidKState]
      omega
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

theorem odd_midk_iterate (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y n : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2)
    (hn1 : 1 ≤ n) (hn : n < m / 2) :
    iterate (next m hm) (3 * n) (sectionPoint m y (m / 2 + 1) hy (by omega) hm) =
      oddMidKState m y n (odd_k_bounds m n hm11 hodd hn).1 hy (odd_k_bounds m n hm11 hodd hn).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simpa using odd_midk_open m hm hm11 y hy hy2 hyh
    · have hprev := ih (by omega) (by omega)
      have hsk : n + 1 < m / 2 + 1 := by omega
      have hblock := odd_midk_block m hm y n hy hy2 hyh (by omega) (by omega) (by
        have := odd_k_bounds m (n + 1) hm11 hodd hn
        omega) hsk
      have hadd :
          iterate (next m hm) (3 * (n + 1)) (sectionPoint m y (m / 2 + 1) hy (by omega) hm) =
            iterate (next m hm) 3
              (iterate (next m hm) (3 * n) (sectionPoint m y (m / 2 + 1) hy (by omega) hm)) := by
        have := iterate_add (next m hm) (3 * n) 3
          (sectionPoint m y (m / 2 + 1) hy (by omega) hm)
        simpa [Nat.mul_succ, Nat.add_comm] using this
      rw [hadd, hprev]
      exact hblock

theorem odd_midk_wrap (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    let s := m / 2 - 1
    next m hm (next m hm (next m hm (oddMidKState m y s (by omega) hy (by omega)))) =
      { x := m / 2, y := y, z := 0
        hx := by omega, hy := hy, hz := Nat.lt_trans Nat.zero_lt_one hm } := by
  let s := m / 2 - 1
  have hs : s < m := by
    have : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
    omega
  have hks : m / 2 + 1 + s < m := by
    have : m / 2 + 1 + s = m - 1 := by
      have : m = 2 * (m / 2) + 1 := by omega
      omega
    omega
  let a := oddMidKState m y s hs hy hks
  have hthird : m / 2 + 1 + s = m - 1 := by omega
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y := rfl
    have hz' : a.z = m - 1 := by simp [a, oddMidKState, hthird]
    rw [hy', hz']
    exact bump_of_low_row m y (m - 1) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := y, y := m - 1, z := m / 2
      hx := hy, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddMidKState]
    · simp [next_y, a, b, oddMidKState, hthird]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = s := rfl
      rw [hz', hx]
      have : s + 1 = m / 2 := by omega
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = false := by
    have hlow : m / 2 < m / 2 + 1 := by omega
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 = 1 ∧ m / 2 + 2 ≤ m - 1) := by
      intro h; omega
    simpa [b] using save_high_low m (m - 1) (m / 2) (by omega) hlow hex
  let c : Vertex m :=
    { x := m - 1, y := m / 2, z := y, hx := by omega, hy := by omega, hz := hy }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    have hlow : m / 2 < m / 2 + 1 := by omega
    have hy1 : y ≠ 1 := by omega
    simpa [c] using bump_of_low_row m (m / 2) y hlow (by omega) hy1
  let d : Vertex m :=
    { x := m / 2, y := y, z := 0
      hx := by omega, hy := hy, hz := Nat.lt_trans Nat.zero_lt_one hm }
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

/-- Middle rows `2 ≤ y ≤ m/2` on column `k` return to `(k, y)`. -/
theorem return_odd_mid_colk (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    firstReturn m hm y (m / 2 + 1) hy (by omega) =
      sectionPoint m (m / 2 + 1) y (by omega) hy hm := by
  let v0 := sectionPoint m y (m / 2 + 1) hy (by omega) hm
  let n := m / 2 - 1
  have hn1 : 1 ≤ n := by omega
  have hnlt : n < m / 2 := by
    have : m = 2 * (m / 2) + 1 := by omega
    omega
  have hiter := odd_midk_iterate m hm hodd hm11 y n hy hy2 hyh hn1 hnlt
  have hwrap := odd_midk_wrap m hm hodd hm11 y hy hy2 hyh
  let vlast : Vertex m :=
    { x := m / 2, y := y, z := 0
      hx := by omega, hy := hy, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hto : iterate (next m hm) (3 * n + 3) v0 = vlast := by
    have hadd := iterate_add (next m hm) (3 * n) 3 v0
    rw [hadd, hiter]
    exact hwrap
  have hbL : bump m vlast.y vlast.z = true := by
    have hy' : vlast.y = y := rfl
    have hz' : vlast.z = 0 := rfl
    rw [hy', hz']
    exact bump_of_low_row m y 0 (by omega) (by omega) (by omega)
  let vtail : Vertex m :=
    { x := y, y := 0, z := m / 2 + 1
      hx := hy, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have htail1 : next m hm vlast = vtail := by
    apply Vertex.ext
    · simp [next_x, vlast, vtail]
    · simp [next_y, vlast, vtail]
    · have hz' := next_z_bump m hm vlast hbL
      change (next m hm vlast).z = m / 2 + 1
      rw [hz']
      have hx : vlast.x = m / 2 := rfl
      rw [hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hbT : bump m vtail.y vtail.z = false := by
    simpa [vtail] using save_zero_nonzero m (m / 2 + 1) (by omega)
  let target := sectionPoint m (m / 2 + 1) y (by omega) hy hm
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
            have hz' : v0.z = m / 2 + 1 := rfl
            rw [hy', hz']
            exact bump_of_low_row m y (m / 2 + 1) (by omega) (by omega) (by omega)
          let v1 : Vertex m :=
            { x := y, y := m / 2 + 1, z := 1, hx := hy, hy := by omega, hz := by omega }
          have h1 : next m hm v0 = v1 := by
            apply Vertex.ext
            · simp [next_x, v0, v1, sectionPoint]
            · simp [next_y, v0, v1, sectionPoint]
            · have hz' := next_z_bump m hm v0 hb0
              change (next m hm v0).z = 1
              rw [hz']
              simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
          have hx2 : (next m hm v1).x = m / 2 + 1 := by simp [next_x, v1]
          simp [iterate, h1, hx2]
      · have hq1 : 1 ≤ q := by omega
        have hqlt : q < m / 2 := by omega
        have hstate := odd_midk_iterate m hm hodd hm11 y q hy hy2 hyh hq1 hqlt
        by_cases hr0 : r = 0
        · have hjq : j = 3 * q := by omega
          rw [hjq, hstate]
          simp [oddMidKState]
          omega
        · by_cases hr1 : r = 1
          · have hjq : j = 3 * q + 1 := by omega
            have hstep : iterate (next m hm) (3 * q + 1) v0 =
                next m hm (iterate (next m hm) (3 * q) v0) :=
              iterate_succ (next m hm) (3 * q) v0
            rw [hjq, hstep, hstate]
            simp [next_x, oddMidKState]
            omega
          · have hjq : j = 3 * q + 2 := by omega
            have hstep : iterate (next m hm) (3 * q + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * q) v0)) := by
              have hA := iterate_succ (next m hm) (3 * q + 1) v0
              have hB := iterate_succ (next m hm) (3 * q) v0
              simpa [hB] using hA
            rw [hjq, hstep, hstate]
            simp [next_x, next_y, oddMidKState]
    · have hj : j = 3 * n + 1 ∨ j = 3 * n + 2 ∨ j = 3 * n + 3 ∨ j = 3 * n + 4 := by omega
      have hstate := odd_midk_iterate m hm hodd hm11 y n hy hy2 hyh hn1 hnlt
      rcases hj with hj | hj | hj | hj
      · rw [hj]
        have hstep : iterate (next m hm) (3 * n + 1) v0 =
            next m hm (iterate (next m hm) (3 * n) v0) :=
          iterate_succ (next m hm) (3 * n) v0
        rw [hstep, hstate]
        simp [next_x, oddMidKState]
        omega
      · rw [hj]
        have hstep : iterate (next m hm) (3 * n + 2) v0 =
            next m hm (next m hm (iterate (next m hm) (3 * n) v0)) := by
          have hA := iterate_succ (next m hm) (3 * n + 1) v0
          have hB := iterate_succ (next m hm) (3 * n) v0
          simpa [hB] using hA
        rw [hstep, hstate]
        simp [next_x, next_y, oddMidKState]
      · rw [hj, hto]
        simp [vlast]
        omega
      · rw [hj]
        have hstep : iterate (next m hm) (3 * n + 4) v0 =
            next m hm (iterate (next m hm) (3 * n + 3) v0) :=
          iterate_succ (next m hm) (3 * n + 3) v0
        rw [hstep, hto, htail1]
        simp [vtail]
        omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ (3 * n + 5) v0 target (by omega) (by omega) hhit
    (by simp [target, sectionPoint]) hmin

end KnuthEx225
