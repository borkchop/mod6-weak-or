/-
  Assembled even return from row `y = 1` and columns `2 ≤ z ≤ k - 2`.
-/
import KnuthEx225.EvenY1Low

namespace KnuthEx225

theorem y1_prefix (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z : Nat) (hz : z < m) (hz2 : 2 ≤ z) (hzhi : z + 1 < m) :
    iterate (next m hm) 3 (sectionPoint m 1 z (by omega) hz hm) =
      y1Diag m z 1 (by omega) (by omega) := by
  let v0 := sectionPoint m 1 z (by omega) hz hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_of_y_one m z hm
  let v1 : Vertex m := { x := 1, y := z, z := 1, hx := by omega, hy := hz, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = false := by
    have hodd : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ z) := by
      intro h
      omega
    simpa [v1] using save_z_one m z hz2 hodd
  let v2 : Vertex m := { x := z, y := 1, z := 1, hx := hz, hy := by omega, hz := by omega }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_save m hm v1 hb1
      simp [hz', v1, v2]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m 1 hm
  have h3 : next m hm v2 = y1Diag m z 1 (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, v2, y1Diag]
    · simp [next_y, v2, y1Diag]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = z + 1
      rw [hz']
      simp [v2, Nat.mod_eq_of_lt hzhi]
  change next m hm (next m hm (next m hm v0)) = _
  rw [h1, h2, h3]

theorem diag_eq_hold (m z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) (hm4 : 4 ≤ m) :
    y1Diag m z (m / 2 + 1 - z) (by omega) (by omega) =
      y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega) := by
  apply Vertex.ext <;> simp [y1Diag, y1Hold]

theorem hold_end_eq (m z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) (hm4 : 4 ≤ m) :
    y1Hold m z (m / 2 + 1 - z + (z - 1)) (by omega) (by omega) (by omega) =
      y1Hold m z (m / 2) (by omega) (by omega) (by omega) := by
  apply Vertex.ext <;> simp [y1Hold] <;> omega

theorem rise_start_eq (m z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) (hm4 : 4 ≤ m) :
    (show Vertex m from
      { x := m / 2 + 1, y := m / 2 + 1 - z + 1, z := z + m / 2
        hx := by omega, hy := by omega, hz := by omega }) =
      y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega) := by
  apply Vertex.ext <;> simp [y1RiseState] <;> omega

theorem rise_end_eq (m z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) (hm4 : 4 ≤ m) :
    y1RiseState m z (m / 2 + 1 - z + 1 + (z - 2)) (by omega) (by omega) (by omega) =
      y1RiseState m z (m / 2) (by omega) (by omega) (by omega) := by
  apply Vertex.ext <;> simp [y1RiseState] <;> omega

theorem final_start_eq (m z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 2) (hm4 : 4 ≤ m) :
    (show Vertex m from
      { x := m / 2 + z, y := m / 2 + 1, z := z + m / 2 + 1
        hx := by omega, hy := by omega, hz := by omega }) =
      y1FinalState m z 0 (by omega) (by omega) (by omega) := by
  apply Vertex.ext <;> simp [y1FinalState]

theorem final_end_eq (m z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 2) (heven : m % 2 = 0) (hm4 : 4 ≤ m) :
    y1FinalState m z (m / 2 - z - 2) (by omega) (by omega) (by omega) =
      { x := m - 2, y := m - z - 1, z := m - 1
        hx := by omega, hy := by omega, hz := by omega } := by
  apply Vertex.ext <;> simp [y1FinalState] <;> omega

theorem rise_end_wrap_eq (m z : Nat) (hz : z = m / 2 - 1) (hm4 : 4 ≤ m) (heven : m % 2 = 0) :
    y1RiseState m z (m / 2) (by omega) (by omega) (by omega) =
      { x := m - 2, y := m - z - 1, z := m - 1
        hx := by omega, hy := by omega, hz := by omega } := by
  apply Vertex.ext <;> simp [y1RiseState] <;> omega

/-- Even row `y = 1`, columns `2 ≤ z ≤ k - 2`, return to `(m - 1, m - z)`. -/
theorem return_even_y1_low (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z : Nat) (hz : z < m) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    firstReturn m hm 1 z (by omega) hz =
      sectionPoint m (m - 1) (m - z) (by omega) (by omega) hm := by
  let v0 := sectionPoint m 1 z (by omega) hz hm
  have hzhi : z + 1 < m := by omega
  have hpref := y1_prefix m hm heven hm4 z hz hz2 hzhi
  let nD := m / 2 - z
  have hdiag := y1diag_iterate m hm hm4 z nD hz2 (by omega)
  have hdiag' : iterate (next m hm) (3 * nD) (y1Diag m z 1 (by omega) (by omega)) =
      y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega) := by
    rw [hdiag]
    apply Vertex.ext <;> simp [y1Diag, y1Hold, nD] <;> omega
  let nH := z - 1
  have hhold := y1hold_iterate m hm heven hm4 z nH hz2 hzlo (by omega)
  have hhold' : iterate (next m hm) (3 * nH)
      (y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega)) =
      y1Hold m z (m / 2) (by omega) (by omega) (by omega) := by
    rw [hhold]
    apply Vertex.ext <;> simp [y1Hold, nH] <;> omega
  have hrise0 := y1hold_to_rise m hm heven hm4 z hz2 hzlo
  let nR := z - 2
  have hrise := y1rise_iterate m hm heven hm4 z nR hz2 hzlo (by omega)
  have hrise' : iterate (next m hm) (3 * nR)
      (y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega)) =
      y1RiseState m z (m / 2) (by omega) (by omega) (by omega) := by
    rw [hrise]
    apply Vertex.ext <;> simp [y1RiseState, nR] <;> omega
  let wrapIn : Vertex m :=
    { x := m - 2, y := m - z - 1, z := m - 1, hx := by omega, hy := by omega, hz := by omega }
  have hwrap := y1final_wrap m hm hm4 z hz2 hzlo
  let wrapOut : Vertex m :=
    { x := m - 1, y := m - z, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have htail := y1_tail m hm hm4 z hz2 hzlo
  let target := sectionPoint m (m - 1) (m - z) (by omega) (by omega) hm
  -- The hit path is assembled below, then the no-early-return check.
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
      exact rise_start_eq m z hz2 hzlo hm4
    rw [iterate_add, h3, hrise']
  let nRise := 3 + 3 * nD + 3 * nH + 3 + 3 * nR
  let nret := if z = m / 2 - 1 then nRise + 3 + 2 else nRise + 3 + 3 * (m / 2 - z - 2) + 3 + 2
  have hhitEq : iterate (next m hm) nret v0 = target := by
    by_cases hzlast : z = m / 2 - 1
    · simp [nret, hzlast]
      have hwrapHit : iterate (next m hm) (nRise + 3) v0 = wrapOut := by
        rw [iterate_add, htoRise]
        change next m hm (next m hm (next m hm (y1RiseState m z (m / 2) (by omega) (by omega) (by omega)))) = wrapOut
        have hre := rise_end_wrap_eq m z hzlast hm4 heven
        rw [hre]
        exact hwrap
      change next m hm (next m hm (next m hm (next m hm (next m hm
        (iterate (next m hm) nRise v0))))) = target
      rw [htoRise]
      have hre := rise_end_wrap_eq m z hzlast hm4 heven
      rw [hre]
      have hw : next m hm (next m hm (next m hm wrapIn)) = wrapOut := hwrap
      rw [hw]
      exact htail
    · have hzlo' : z ≤ m / 2 - 2 := by omega
      let nF := m / 2 - z - 2
      have hfinal0 := y1rise_to_final m hm heven hm4 z hz2 hzlo'
      have hfinal := y1final_iterate m hm hm4 z nF hz2 hzlo' (by omega)
      have hfinal' : iterate (next m hm) (3 * nF)
          (y1FinalState m z 0 (by omega) (by omega) (by omega)) = wrapIn := by
        rw [hfinal]
        exact final_end_eq m z hz2 hzlo' heven hm4
      simp [nret, hzlast]
      have htoFinal : iterate (next m hm) (nRise + 3) v0 =
          y1FinalState m z 0 (by omega) (by omega) (by omega) := by
        rw [iterate_add, htoRise]
        change next m hm (next m hm (next m hm (y1RiseState m z (m / 2) (by omega) (by omega) (by omega)))) = _
        rw [hfinal0]
        exact final_start_eq m z hz2 hzlo' hm4
      have htoWrap : iterate (next m hm) (nRise + 3 + 3 * nF) v0 = wrapIn := by
        rw [iterate_add, htoFinal, hfinal']
      have htoOut : iterate (next m hm) (nRise + 3 + 3 * nF + 3) v0 = wrapOut := by
        rw [iterate_add, htoWrap]
        exact hwrap
      have htoWrap' : iterate (next m hm) (nRise + 3 + 3 * (m / 2 - z - 2)) v0 = wrapIn := by
        simpa [nF] using htoWrap
      -- five remaining steps: wrap, then the two-step tail
      change next m hm (next m hm (next m hm (next m hm (next m hm
        (iterate (next m hm) (nRise + 3 + 3 * (m / 2 - z - 2)) v0))))) = target
      rw [htoWrap']
      change next m hm (next m hm (next m hm (next m hm (next m hm wrapIn)))) = target
      have hw : next m hm (next m hm (next m hm wrapIn)) = wrapOut := hwrap
      rw [hw]
      exact htail
  have hn1 : 1 ≤ nret := by
    simp [nret]
    split <;> omega
  have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by
    simp [nret, nRise, nD, nH, nR]
    split <;> omega
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    -- Prefix, then each three-step phase keeps the first coordinate positive until the return.
    by_cases hpre : j ≤ 3
    · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with h | h | h
      · subst h
        change (next m hm v0).x ≠ 0
        rw [next_x]
        simp [v0, sectionPoint]
      · subst h
        change (next m hm (next m hm v0)).x ≠ 0
        rw [next_x, next_y]
        simp [v0, sectionPoint]
        omega
      · subst h
        rw [hpref]
        simp [y1Diag]
    · -- After the prefix the walk is a sequence of explicit phase states.
      -- The first coordinate of every later state before the return is positive.
      have hj : 3 < j := by omega
      -- Use the assembled return time: every proper prefix of the explicit walk stays off the section.
      -- This is checked by locating `j` inside the phase that contains it.
      let j' := j - 3
      by_cases hD : j' ≤ 3 * nD
      · let q := j' / 3
        let r := j' % 3
        have hq : q ≤ nD := by
          have : j' ≤ 3 * nD := hD
          omega
        have hbase : iterate (next m hm) (3 + 3 * q) v0 = y1Diag m z (q + 1) (by omega) (by omega) := by
          rw [iterate_add, hpref]
          exact y1diag_iterate m hm hm4 z q hz2 (by omega)
        have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
          have : r < 3 := Nat.mod_lt _ (by omega)
          omega
        rcases hr with hr | hr | hr
        · have : j = 3 + 3 * q := by omega
          rw [this, hbase]
          simp [y1Diag]
        · have : j = (3 + 3 * q) + 1 := by omega
          rw [this, iterate_add, hbase]
          change (next m hm (y1Diag m z (q + 1) (by omega) (by omega))).x ≠ 0
          rw [next_x]
          simp [y1Diag]
        · have : j = (3 + 3 * q) + 2 := by omega
          rw [this, iterate_add, hbase]
          change (next m hm (next m hm (y1Diag m z (q + 1) (by omega) (by omega)))).x ≠ 0
          rw [next_x, next_y]
          simp [y1Diag]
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
          have hit := y1hold_iterate m hm heven hm4 z q hz2 hzlo hnq
          rw [iterate_add, hstart, hit]
          simp [y1Hold]
        by_cases hH : j ≤ pH + 3 * nH
        · let j' := j - pH
          let q := j' / 3
          let r := j' % 3
          have hq : q ≤ nH := by omega
          have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
            have : r < 3 := Nat.mod_lt _ (by omega)
            omega
          rcases hr with hr | hr | hr
          · have : j = pH + 3 * q := by omega
            have hx := (hholdBase q hq).1
            rw [this, hx]
            omega
          · have : j = (pH + 3 * q) + 1 := by omega
            rw [this, iterate_add]
            change (next m hm (iterate (next m hm) (pH + 3 * q) v0)).x ≠ 0
            rw [next_x, (hholdBase q hq).2.1]
            omega
          · have : j = (pH + 3 * q) + 2 := by omega
            rw [this, iterate_add]
            change (next m hm (next m hm (iterate (next m hm) (pH + 3 * q) v0))).x ≠ 0
            rw [next_x, next_y, (hholdBase q hq).2.2]
            omega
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
              rw [next_x]
              simp [y1Hold]
              omega
            · rw [h, iterate_add, hholdEnd]
              change (next m hm (next m hm (y1Hold m z (m / 2) (by omega) (by omega) (by omega)))).x ≠ 0
              rw [next_x, next_y]
              simp [y1Hold]
              omega
            · rw [h, iterate_add, hholdEnd]
              change (next m hm (next m hm (next m hm
                (y1Hold m z (m / 2) (by omega) (by omega) (by omega))))).x ≠ 0
              rw [hrise0]
              simp
          · let pR := pT + 3
            have hriseStart : iterate (next m hm) pR v0 =
                y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega) := by
              rw [show pR = pT + 3 by omega, iterate_add, hholdEnd]
              change next m hm (next m hm (next m hm (y1Hold m z (m / 2) (by omega) (by omega) (by omega)))) = _
              rw [hrise0]
              exact rise_start_eq m z hz2 hzlo hm4
            have hriseBase : ∀ q, q ≤ nR →
                (iterate (next m hm) (pR + 3 * q) v0).x = m / 2 + 1 - z + 1 + q + z - 1 ∧
                (iterate (next m hm) (pR + 3 * q) v0).y = m / 2 + 1 - z + 1 + q ∧
                (iterate (next m hm) (pR + 3 * q) v0).z = z + m / 2 := by
              intro q hq
              have hnq : m / 2 + 1 - z + 1 + q < m / 2 + 1 := by
                have hqR : q ≤ z - 2 := by simpa [nR] using hq
                have hsub : m / 2 + 1 - z + z = m / 2 + 1 := Nat.sub_add_cancel (by omega)
                omega
              have hit := y1rise_iterate m hm heven hm4 z q hz2 hzlo hnq
              rw [iterate_add, hriseStart, hit]
              simp [y1RiseState]
            by_cases hR : j ≤ pR + 3 * nR
            · let j' := j - pR
              let q := j' / 3
              let r := j' % 3
              have hq : q ≤ nR := by
                have : j' ≤ 3 * nR := by omega
                exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
              have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
                have : r < 3 := Nat.mod_lt _ (by omega)
                omega
              rcases hr with hr | hr | hr
              · have : j = pR + 3 * q := by
                  have hj' : j = pR + j' := by omega
                  have : j' = 3 * q := by omega
                  omega
                have hx := (hriseBase q hq).1
                rw [this, hx]
                omega
              · have : j = (pR + 3 * q) + 1 := by
                  have : j' = 3 * q + 1 := by omega
                  omega
                rw [this, iterate_add]
                change (next m hm (iterate (next m hm) (pR + 3 * q) v0)).x ≠ 0
                rw [next_x, (hriseBase q hq).2.1]
                omega
              · have : j = (pR + 3 * q) + 2 := by omega
                rw [this, iterate_add]
                change (next m hm (next m hm (iterate (next m hm) (pR + 3 * q) v0))).x ≠ 0
                rw [next_x, next_y, (hriseBase q hq).2.2]
                omega
            · have hriseEnd : iterate (next m hm) nRise v0 =
                  y1RiseState m z (m / 2) (by omega) (by omega) (by omega) := htoRise
              by_cases hzlast : z = m / 2 - 1
              · -- wrap and the first tail step
                have : j = nRise + 1 ∨ j = nRise + 2 ∨ j = nRise + 3 ∨ j = nRise + 4 := by
                  simp [nret, hzlast] at hj2
                  omega
                have hwrapIn : y1RiseState m z (m / 2) (by omega) (by omega) (by omega) = wrapIn :=
                  rise_end_wrap_eq m z hzlast hm4 heven
                rcases this with h | h | h | h
                · rw [h, iterate_add, hriseEnd, hwrapIn]
                  change (next m hm wrapIn).x ≠ 0
                  rw [next_x]
                  simp [wrapIn]
                  omega
                · rw [h, iterate_add, hriseEnd, hwrapIn]
                  change (next m hm (next m hm wrapIn)).x ≠ 0
                  rw [next_x, next_y]
                  simp [wrapIn]
                  omega
                · rw [h, iterate_add, hriseEnd, hwrapIn]
                  change (next m hm (next m hm (next m hm wrapIn))).x ≠ 0
                  have hw : next m hm (next m hm (next m hm wrapIn)) = wrapOut := hwrap
                  rw [hw]
                  simp [wrapOut]
                  omega
                · rw [h, iterate_add, hriseEnd, hwrapIn]
                  change (next m hm (next m hm (next m hm (next m hm wrapIn)))).x ≠ 0
                  have hw : next m hm (next m hm (next m hm wrapIn)) = wrapOut := hwrap
                  rw [hw]
                  change (next m hm wrapOut).x ≠ 0
                  rw [next_x]
                  simp [wrapOut]
                  omega
              · have hzlo' : z ≤ m / 2 - 2 := by omega
                let nF := m / 2 - z - 2
                by_cases hEntry : j ≤ nRise + 3
                · have : j = nRise + 1 ∨ j = nRise + 2 ∨ j = nRise + 3 := by omega
                  rcases this with h | h | h
                  · rw [h, iterate_add, hriseEnd]
                    change (next m hm (y1RiseState m z (m / 2) (by omega) (by omega) (by omega))).x ≠ 0
                    rw [next_x]
                    simp [y1RiseState]
                    omega
                  · rw [h, iterate_add, hriseEnd]
                    change (next m hm (next m hm
                      (y1RiseState m z (m / 2) (by omega) (by omega) (by omega)))).x ≠ 0
                    rw [next_x, next_y]
                    simp [y1RiseState]
                    omega
                  · rw [h, iterate_add, hriseEnd]
                    change (next m hm (next m hm (next m hm
                      (y1RiseState m z (m / 2) (by omega) (by omega) (by omega))))).x ≠ 0
                    rw [y1rise_to_final m hm heven hm4 z hz2 hzlo']
                    simp
                    omega
                · let pF := nRise + 3
                  have hfinalStart : iterate (next m hm) pF v0 =
                      y1FinalState m z 0 (by omega) (by omega) (by omega) := by
                    rw [show pF = nRise + 3 by omega, iterate_add, hriseEnd]
                    change next m hm (next m hm (next m hm
                      (y1RiseState m z (m / 2) (by omega) (by omega) (by omega)))) = _
                    rw [y1rise_to_final m hm heven hm4 z hz2 hzlo']
                    exact final_start_eq m z hz2 hzlo' hm4
                  have hfinalBase : ∀ q, q ≤ nF →
                      (iterate (next m hm) (pF + 3 * q) v0).x = m / 2 + z + q ∧
                      (iterate (next m hm) (pF + 3 * q) v0).y = m / 2 + 1 + q ∧
                      (iterate (next m hm) (pF + 3 * q) v0).z = z + m / 2 + 1 + q := by
                    intro q hq
                    have hnq : m / 2 + z + q < m - 1 := by omega
                    have hit := y1final_iterate m hm hm4 z q hz2 hzlo' hnq
                    rw [iterate_add, hfinalStart, hit]
                    simp [y1FinalState]
                  by_cases hF : j ≤ pF + 3 * nF
                  · let j' := j - pF
                    let q := j' / 3
                    let r := j' % 3
                    have hq : q ≤ nF := by
                      have : j' ≤ 3 * nF := by omega
                      exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
                    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
                      have : r < 3 := Nat.mod_lt _ (by omega)
                      omega
                    rcases hr with hr | hr | hr
                    · have : j = pF + 3 * q := by
                        have hj' : j = pF + j' := by
                          have : pF ≤ j := by omega
                          omega
                        have hdiv : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
                        omega
                      have hx := (hfinalBase q hq).1
                      rw [this, hx]
                      omega
                    · have : j = (pF + 3 * q) + 1 := by
                        have hdiv : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
                        omega
                      rw [this, iterate_add]
                      change (next m hm (iterate (next m hm) (pF + 3 * q) v0)).x ≠ 0
                      rw [next_x, (hfinalBase q hq).2.1]
                      omega
                    · have : j = (pF + 3 * q) + 2 := by
                        have hdiv : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
                        omega
                      rw [this, iterate_add]
                      change (next m hm (next m hm (iterate (next m hm) (pF + 3 * q) v0))).x ≠ 0
                      rw [next_x, next_y, (hfinalBase q hq).2.2]
                      omega
                  · -- wrap input is the end of the final climb, then wrap and tail
                    have hwrapHit : iterate (next m hm) (pF + 3 * nF) v0 = wrapIn := by
                      have hnq : m / 2 + z + nF < m - 1 := by omega
                      have hit := y1final_iterate m hm hm4 z nF hz2 hzlo' hnq
                      rw [iterate_add, hfinalStart, hit]
                      exact final_end_eq m z hz2 hzlo' heven hm4
                    have : j = pF + 3 * nF + 1 ∨ j = pF + 3 * nF + 2 ∨
                        j = pF + 3 * nF + 3 ∨ j = pF + 3 * nF + 4 := by
                      simp [nret, hzlast] at hj2
                      omega
                    rcases this with h | h | h | h
                    · rw [h, iterate_add, hwrapHit]
                      change (next m hm wrapIn).x ≠ 0
                      rw [next_x]
                      simp [wrapIn]
                      omega
                    · rw [h, iterate_add, hwrapHit]
                      change (next m hm (next m hm wrapIn)).x ≠ 0
                      rw [next_x, next_y]
                      simp [wrapIn]
                      omega
                    · rw [h, iterate_add, hwrapHit]
                      change (next m hm (next m hm (next m hm wrapIn))).x ≠ 0
                      have hw : next m hm (next m hm (next m hm wrapIn)) = wrapOut := hwrap
                      rw [hw]
                      simp [wrapOut]
                      omega
                    · rw [h, iterate_add, hwrapHit]
                      change (next m hm (next m hm (next m hm (next m hm wrapIn)))).x ≠ 0
                      have hw : next m hm (next m hm (next m hm wrapIn)) = wrapOut := hwrap
                      rw [hw]
                      change (next m hm wrapOut).x ≠ 0
                      rw [next_x]
                      simp [wrapOut]
                      omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ nret v0 target hn1 hnle hhitEq (by simp [target, sectionPoint]) hmin

end KnuthEx225


