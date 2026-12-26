/-
  Odd row `y = 1`, columns `2 ≤ z ≤ m/2 - 1`.
-/
import KnuthEx225.OddLow
import KnuthEx225.EvenY1Return

namespace KnuthEx225

theorem odd_y1rise_to_final (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    next m hm (next m hm (next m hm
        (y1RiseState m z (m / 2) (by omega) (by omega) (by omega)))) =
      { x := m / 2 + z, y := m / 2 + 1, z := z + m / 2 + 1
        hx := by omega, hy := by omega, hz := by omega } := by
  let a := y1RiseState m z (m / 2) (by omega) (by omega) (by omega)
  have ha : a.x = m / 2 + z - 1 ∧ a.y = m / 2 ∧ a.z = z + m / 2 := by
    simp [a, y1RiseState]
  have hb0 : bump m a.y a.z = true := by
    rw [ha.2.1, ha.2.2]
    exact bump_of_low_row m (m / 2) (z + m / 2) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := m / 2, y := z + m / 2, z := m / 2 + z
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, b, ha.2.1]
    · simp [next_y, b, ha.2.2]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = m / 2 + z
      rw [hz', ha.1]
      have : m / 2 + z - 1 + 1 = m / 2 + z := by omega
      simp [this, Nat.mod_eq_of_lt (show m / 2 + z < m by omega)]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m (z + m / 2) (m / 2 + z) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := z + m / 2, y := m / 2 + z, z := m / 2 + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = m / 2 + 1
      rw [hz']
      simp [b, Nat.mod_eq_of_lt (show m / 2 + 1 < m by omega)]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_high_high m (m / 2 + z) (m / 2 + 1) hm (by omega) (by omega)
  have hstep : next m hm c =
      { x := m / 2 + z, y := m / 2 + 1, z := z + m / 2 + 1
        hx := by omega, hy := by omega, hz := by omega } := by
    apply Vertex.ext
    · simp [next_x, c]
    · simp [next_y, c]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = z + m / 2 + 1
      rw [hz']
      have hlt : z + m / 2 + 1 < m := by omega
      simp [c, Nat.mod_eq_of_lt hlt]
  rw [hab, hbc, hstep]

theorem odd_final_start_eq (m z : Nat) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    (show Vertex m from
      { x := m / 2 + z, y := m / 2 + 1, z := z + m / 2 + 1
        hx := by omega, hy := by omega, hz := by omega }) =
      y1FinalState m z 0 (by omega) (by omega) (by omega) := by
  apply Vertex.ext <;> simp [y1FinalState]

theorem odd_y1final_iterate (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (z n : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (hn : m / 2 + z + n < m - 1) :
    iterate (next m hm) (3 * n)
        (y1FinalState m z 0 (by omega) (by omega) (by omega)) =
      y1FinalState m z n (by omega) (by omega) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : m / 2 + z + n < m - 1 := by omega
    have hprev := ih hn'
    have hblock := y1final_block m hm (by omega) (m / 2 + z + n) (m / 2 + 1 + n) (z + m / 2 + 1 + n)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd :
        iterate (next m hm) (3 * (n + 1)) (y1FinalState m z 0 (by omega) (by omega) (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * n) (y1FinalState m z 0 (by omega) (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3 (y1FinalState m z 0 (by omega) (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    change next m hm (next m hm (next m hm
        (y1FinalState m z n (by omega) (by omega) (by omega)))) = _
    simpa [y1FinalState, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hblock

theorem odd_final_end_eq (m z : Nat) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    y1FinalState m z (m / 2 - z - 1) (by omega) (by omega) (by omega) =
      { x := m - 2, y := m - z - 1, z := m - 1
        hx := by omega, hy := by omega, hz := by omega } := by
  apply Vertex.ext <;> simp [y1FinalState] <;> omega

/-- Odd row `y = 1`, columns `2 ≤ z ≤ m/2 - 1`, return to `(m - 1, m - z)`. -/
theorem return_odd_y1_low (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (z : Nat) (hz : z < m) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    firstReturn m hm 1 z (by omega) hz =
      sectionPoint m (m - 1) (m - z) (by omega) (by omega) hm := by
  let v0 := sectionPoint m 1 z (by omega) hz hm
  have hzhi : z + 1 < m := by omega
  have hpref := y1_prefix m hm (by omega) z hz hz2 hzhi (by omega)
  let nD := m / 2 - z
  have hdiag := y1diag_iterate m hm (by omega) z nD hz2 (by omega)
  have hdiag' : iterate (next m hm) (3 * nD) (y1Diag m z 1 (by omega) (by omega)) =
      y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega) := by
    rw [hdiag]
    apply Vertex.ext <;> simp [y1Diag, y1Hold, nD] <;> omega
  let nH := z - 1
  have hhold := y1hold_iterate m hm (by omega) z nH hz2 hzlo (by omega)
  have hhold' : iterate (next m hm) (3 * nH)
      (y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega)) =
      y1Hold m z (m / 2) (by omega) (by omega) (by omega) := by
    rw [hhold]
    apply Vertex.ext <;> simp [y1Hold, nH] <;> omega
  have hrise0 := y1hold_to_rise m hm (by omega) z hz2 hzlo
  let nR := z - 2
  have hrise := y1rise_iterate m hm (by omega) z nR hz2 hzlo (by omega)
  have hrise' : iterate (next m hm) (3 * nR)
      (y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega)) =
      y1RiseState m z (m / 2) (by omega) (by omega) (by omega) := by
    rw [hrise]
    apply Vertex.ext <;> simp [y1RiseState, nR] <;> omega
  let wrapIn : Vertex m :=
    { x := m - 2, y := m - z - 1, z := m - 1, hx := by omega, hy := by omega, hz := by omega }
  have hwrap := y1final_wrap m hm (by omega) z hz2 hzlo
  let wrapOut : Vertex m :=
    { x := m - 1, y := m - z, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have htail := y1_tail m hm (by omega) z hz2 hzlo
  let target := sectionPoint m (m - 1) (m - z) (by omega) (by omega) hm
  have htoRise : iterate (next m hm) (3 + 3 * nD + 3 * nH + 3 + 3 * nR) v0 =
      y1RiseState m z (m / 2) (by omega) (by omega) (by omega) := by
    have h1 : iterate (next m hm) (3 + 3 * nD) v0 =
        y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega) := by
      rw [iterate_add, hpref, hdiag']
    have h2 : iterate (next m hm) (3 + 3 * nD + 3 * nH) v0 =
        y1Hold m z (m / 2) (by omega) (by omega) (by omega) := by
      rw [iterate_add, h1, hhold']
    have h3 : iterate (next m hm) (3 + 3 * nD + 3 * nH + 3) v0 =
        y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega) := by
      rw [iterate_add, h2]
      change next m hm (next m hm (next m hm (y1Hold m z (m / 2) (by omega) (by omega) (by omega)))) = _
      rw [hrise0]
      exact rise_start_eq m z hz2 hzlo (by omega)
    rw [iterate_add, h3, hrise']
  let nRise := 3 + 3 * nD + 3 * nH + 3 + 3 * nR
  let nF := m / 2 - z - 1
  let nret := nRise + 3 + 3 * nF + 3 + 2
  have hfinal0 := odd_y1rise_to_final m hm hodd hm11 z hz2 hzlo
  have htoFinal : iterate (next m hm) (nRise + 3) v0 =
      y1FinalState m z 0 (by omega) (by omega) (by omega) := by
    rw [iterate_add, htoRise]
    change next m hm (next m hm (next m hm (y1RiseState m z (m / 2) (by omega) (by omega) (by omega)))) = _
    rw [hfinal0]
    exact odd_final_start_eq m z hodd hm11 hz2 hzlo
  have htoWrap : iterate (next m hm) (nRise + 3 + 3 * nF) v0 = wrapIn := by
    by_cases hn0 : nF = 0
    · have : nRise + 3 + 3 * nF = nRise + 3 := by omega
      rw [this, htoFinal]
      apply Vertex.ext <;> simp [y1FinalState, wrapIn] <;> omega
    · have hnq : m / 2 + z + nF < m - 1 := by
        -- nF = m/2 - z - 1, and odd m gives m/2 + z + nF = m - 2
        omega
      have hit := odd_y1final_iterate m hm hodd hm11 z nF hz2 hzlo hnq
      rw [iterate_add, htoFinal, hit]
      exact odd_final_end_eq m z hodd hm11 hz2 hzlo
  have hhitEq : iterate (next m hm) nret v0 = target := by
    have htoOut : iterate (next m hm) (nRise + 3 + 3 * nF + 3) v0 = wrapOut := by
      rw [iterate_add, htoWrap]
      exact hwrap
    change next m hm (next m hm (iterate (next m hm) (nRise + 3 + 3 * nF + 3) v0)) = target
    rw [htoOut]
    exact htail
  have hn1 : 1 ≤ nret := by omega
  have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by omega
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    by_cases hpre : j ≤ 3
    · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with h | h | h
      · rw [h]; change (next m hm v0).x ≠ 0; rw [next_x]; simp [v0, sectionPoint]
      · rw [h]; change (next m hm (next m hm v0)).x ≠ 0; rw [next_x, next_y]; simp [v0, sectionPoint]; omega
      · rw [h, hpref]; simp [y1Diag]
    · have hj : 3 < j := by omega
      let j' := j - 3
      by_cases hD : j' ≤ 3 * nD
      · let q := j' / 3
        let r := j' % 3
        have hq : q ≤ nD := by omega
        have hbase : iterate (next m hm) (3 + 3 * q) v0 = y1Diag m z (q + 1) (by omega) (by omega) := by
          rw [iterate_add, hpref]
          exact y1diag_iterate m hm (by omega) z q hz2 (by omega)
        have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
          have : r < 3 := Nat.mod_lt _ (by omega)
          omega
        rcases hr with hr | hr | hr
        · have : j = 3 + 3 * q := by omega
          rw [this, hbase]; simp [y1Diag]
        · have : j = (3 + 3 * q) + 1 := by omega
          rw [this, iterate_add, hbase]
          change (next m hm (y1Diag m z (q + 1) (by omega) (by omega))).x ≠ 0
          rw [next_x]; simp [y1Diag]
        · have : j = (3 + 3 * q) + 2 := by omega
          rw [this, iterate_add, hbase]
          change (next m hm (next m hm (y1Diag m z (q + 1) (by omega) (by omega)))).x ≠ 0
          rw [next_x, next_y]; simp [y1Diag]
      · let pH := 3 + 3 * nD
        have hholdBase : ∀ q, q ≤ nH →
            (iterate (next m hm) (pH + 3 * q) v0).x = m / 2 + 1 - z + q ∧
            (iterate (next m hm) (pH + 3 * q) v0).y = m / 2 + 1 - z ∧
            (iterate (next m hm) (pH + 3 * q) v0).z = z + (m / 2 + 1 - z + q) := by
          intro q hq
          have hstart : iterate (next m hm) pH v0 =
              y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega) := by
            rw [iterate_add, hpref, hdiag']
          have hnq : m / 2 + 1 - z + q < m / 2 + 1 := by omega
          have hit := y1hold_iterate m hm (by omega) z q hz2 hzlo hnq
          rw [iterate_add, hstart, hit]
          simp [y1Hold]
        by_cases hH : j ≤ pH + 3 * nH
        · let jh := j - pH
          let q := jh / 3
          let r := jh % 3
          have hq : q ≤ nH := by omega
          have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
            have : r < 3 := Nat.mod_lt _ (by omega)
            omega
          rcases hr with hr | hr | hr
          · have : j = pH + 3 * q := by omega
            have hx := (hholdBase q hq).1
            rw [this, hx]; omega
          · have : j = (pH + 3 * q) + 1 := by omega
            rw [this, iterate_add]
            change (next m hm (iterate (next m hm) (pH + 3 * q) v0)).x ≠ 0
            rw [next_x, (hholdBase q hq).2.1]; omega
          · have : j = (pH + 3 * q) + 2 := by omega
            rw [this, iterate_add]
            change (next m hm (next m hm (iterate (next m hm) (pH + 3 * q) v0))).x ≠ 0
            rw [next_x, next_y, (hholdBase q hq).2.2]; omega
        · let pT := pH + 3 * nH
          have hholdEnd : iterate (next m hm) pT v0 =
              y1Hold m z (m / 2) (by omega) (by omega) (by omega) := by
            have hstart : iterate (next m hm) pH v0 =
                y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega) := by
              rw [iterate_add, hpref, hdiag']
            rw [show pT = pH + 3 * nH by omega, iterate_add, hstart, hhold']
          by_cases hT : j ≤ pT + 3
          · have : j = pT + 1 ∨ j = pT + 2 ∨ j = pT + 3 := by omega
            rcases this with h | h | h
            · rw [h, iterate_add, hholdEnd]
              change (next m hm (y1Hold m z (m / 2) (by omega) (by omega) (by omega))).x ≠ 0
              rw [next_x]; simp [y1Hold]; omega
            · rw [h, iterate_add, hholdEnd]
              change (next m hm (next m hm (y1Hold m z (m / 2) (by omega) (by omega) (by omega)))).x ≠ 0
              rw [next_x, next_y]; simp [y1Hold]; omega
            · rw [h, iterate_add, hholdEnd]
              change (next m hm (next m hm (next m hm
                (y1Hold m z (m / 2) (by omega) (by omega) (by omega))))).x ≠ 0
              rw [hrise0]; simp
          · let pR := pT + 3
            have hriseStart : iterate (next m hm) pR v0 =
                y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega) := by
              rw [show pR = pT + 3 by omega, iterate_add, hholdEnd]
              change next m hm (next m hm (next m hm (y1Hold m z (m / 2) (by omega) (by omega) (by omega)))) = _
              rw [hrise0]
              exact rise_start_eq m z hz2 hzlo (by omega)
            have hriseBase : ∀ q, q ≤ nR →
                (iterate (next m hm) (pR + 3 * q) v0).x = m / 2 + 1 - z + 1 + q + z - 1 ∧
                (iterate (next m hm) (pR + 3 * q) v0).y = m / 2 + 1 - z + 1 + q ∧
                (iterate (next m hm) (pR + 3 * q) v0).z = z + m / 2 := by
              intro q hq
              have hnq : m / 2 + 1 - z + 1 + q < m / 2 + 1 := by
                have hqR : q ≤ z - 2 := by simpa [nR] using hq
                have hsub : m / 2 + 1 - z + z = m / 2 + 1 := Nat.sub_add_cancel (by omega)
                omega
              have hit := y1rise_iterate m hm (by omega) z q hz2 hzlo hnq
              rw [iterate_add, hriseStart, hit]
              simp [y1RiseState]
            by_cases hR : j ≤ pR + 3 * nR
            · let jr := j - pR
              let q := jr / 3
              let r := jr % 3
              have hq : q ≤ nR := by
                have : jr ≤ 3 * nR := by omega
                exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
              have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
                have : r < 3 := Nat.mod_lt _ (by omega)
                omega
              rcases hr with hr | hr | hr
              · have : j = pR + 3 * q := by omega
                have hx := (hriseBase q hq).1
                rw [this, hx]; omega
              · have : j = (pR + 3 * q) + 1 := by omega
                rw [this, iterate_add]
                change (next m hm (iterate (next m hm) (pR + 3 * q) v0)).x ≠ 0
                rw [next_x, (hriseBase q hq).2.1]; omega
              · have : j = (pR + 3 * q) + 2 := by omega
                rw [this, iterate_add]
                change (next m hm (next m hm (iterate (next m hm) (pR + 3 * q) v0))).x ≠ 0
                rw [next_x, next_y, (hriseBase q hq).2.2]; omega
            · have hriseEnd : iterate (next m hm) nRise v0 =
                  y1RiseState m z (m / 2) (by omega) (by omega) (by omega) := htoRise
              by_cases hEntry : j ≤ nRise + 3
              · have : j = nRise + 1 ∨ j = nRise + 2 ∨ j = nRise + 3 := by omega
                rcases this with h | h | h
                · rw [h, iterate_add, hriseEnd]
                  change (next m hm (y1RiseState m z (m / 2) (by omega) (by omega) (by omega))).x ≠ 0
                  rw [next_x]; simp [y1RiseState]; omega
                · rw [h, iterate_add, hriseEnd]
                  change (next m hm (next m hm
                    (y1RiseState m z (m / 2) (by omega) (by omega) (by omega)))).x ≠ 0
                  rw [next_x, next_y]; simp [y1RiseState]; omega
                · rw [h, iterate_add, hriseEnd]
                  change (next m hm (next m hm (next m hm
                    (y1RiseState m z (m / 2) (by omega) (by omega) (by omega))))).x ≠ 0
                  rw [hfinal0]; simp; omega
              · let pF := nRise + 3
                have hfinalBase : ∀ q, q ≤ nF →
                    (iterate (next m hm) (pF + 3 * q) v0).x = m / 2 + z + q := by
                  intro q hq
                  by_cases hqF : q = nF
                  · subst hqF
                    have hx : wrapIn.x = m - 2 := rfl
                    rw [htoWrap, hx]
                    omega
                  · have hnq : m / 2 + z + q < m - 1 := by omega
                    have hit := odd_y1final_iterate m hm hodd hm11 z q hz2 hzlo hnq
                    rw [iterate_add, htoFinal, hit]
                    simp [y1FinalState]
                by_cases hF : j ≤ pF + 3 * nF
                · let jf := j - pF
                  let q := jf / 3
                  let r := jf % 3
                  have hq : q ≤ nF := by
                    have : jf ≤ 3 * nF := by omega
                    exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
                  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
                    have : r < 3 := Nat.mod_lt _ (by omega)
                    omega
                  rcases hr with hr | hr | hr
                  · have : j = pF + 3 * q := by omega
                    have hx := hfinalBase q hq
                    rw [this, hx]; omega
                  · have : j = (pF + 3 * q) + 1 := by omega
                    rw [this, iterate_add]
                    change (next m hm (iterate (next m hm) (pF + 3 * q) v0)).x ≠ 0
                    rw [next_x]
                    -- the second coordinate is the next x
                    by_cases hqF : q = nF
                    · rw [hqF]
                      have : pF + 3 * nF = nRise + 3 + 3 * nF := by omega
                      rw [this, htoWrap]
                      simp [wrapIn]; omega
                    · have hnq : m / 2 + z + q < m - 1 := by omega
                      have hit := odd_y1final_iterate m hm hodd hm11 z q hz2 hzlo hnq
                      have hy : (iterate (next m hm) (pF + 3 * q) v0).y = m / 2 + 1 + q := by
                        rw [iterate_add, htoFinal, hit]; simp [y1FinalState]
                      rw [hy]; omega
                  · have : j = (pF + 3 * q) + 2 := by omega
                    rw [this, iterate_add]
                    change (next m hm (next m hm (iterate (next m hm) (pF + 3 * q) v0))).x ≠ 0
                    rw [next_x, next_y]
                    by_cases hqF : q = nF
                    · rw [hqF]
                      have : pF + 3 * nF = nRise + 3 + 3 * nF := by omega
                      rw [this, htoWrap]
                      simp [wrapIn]; omega
                    · have hnq : m / 2 + z + q < m - 1 := by omega
                      have hit := odd_y1final_iterate m hm hodd hm11 z q hz2 hzlo hnq
                      have hzc : (iterate (next m hm) (pF + 3 * q) v0).z = z + m / 2 + 1 + q := by
                        rw [iterate_add, htoFinal, hit]; simp [y1FinalState]
                      rw [hzc]; omega
                · have : j = pF + 3 * nF + 1 ∨ j = pF + 3 * nF + 2 ∨
                      j = pF + 3 * nF + 3 ∨ j = pF + 3 * nF + 4 := by omega
                  rcases this with h | h | h | h
                  · rw [h, iterate_add, htoWrap]
                    change (next m hm wrapIn).x ≠ 0
                    rw [next_x]; simp [wrapIn]; omega
                  · rw [h, iterate_add, htoWrap]
                    change (next m hm (next m hm wrapIn)).x ≠ 0
                    rw [next_x, next_y]; simp [wrapIn]; omega
                  · rw [h, iterate_add, htoWrap]
                    change (next m hm (next m hm (next m hm wrapIn))).x ≠ 0
                    rw [hwrap]; simp [wrapOut]; omega
                  · rw [h, iterate_add, htoWrap]
                    change (next m hm (next m hm (next m hm (next m hm wrapIn)))).x ≠ 0
                    rw [hwrap]
                    change (next m hm wrapOut).x ≠ 0
                    rw [next_x]; simp [wrapOut]; omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ nret v0 target hn1 hnle hhitEq (by simp [target, sectionPoint]) hmin

end KnuthEx225
