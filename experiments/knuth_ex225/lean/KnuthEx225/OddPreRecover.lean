/-
  Every odd section point is recovered by the explicit preimage.
-/
import KnuthEx225.OddPreInv

namespace KnuthEx225

theorem oddPre_col1_low (m y : Nat) (hm11 : 11 ≤ m) (hy2 : 2 ≤ y) (hyk : y ≤ m / 2 + 1) :
    oddPre m (oddNext m y 1).1 (oddNext m y 1).2 = (y, 1) := by
  rw [oddNext_col1_low m y hm11 hy2 hyk]
  have h := oddPre_col1_image m (y + 1) hm11 (by omega) (by omega) (by omega) (by omega)
  have hy' : y + 1 - 1 = y := by omega
  simpa [hy'] using h

theorem oddPre_col1_mid (m y : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 2 ≤ y) (hylow : y + 2 < m) :
    oddPre m (oddNext m y 1).1 (oddNext m y 1).2 = (y, 1) := by
  rw [oddNext_col1_mid m y hm11 hyk hylow]
  have h := oddPre_k_col1 m (y + 2) hm11 (by omega) (by omega)
  have hy' : y + 2 - 2 = y := by omega
  simpa [hy'] using h

theorem oddPre_col1_penult (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (oddNext m (m - 2) 1).1 (oddNext m (m - 2) 1).2 = (m - 2, 1) := by
  rw [oddNext_col1_penult m hm11]
  exact oddPre_penult_image m hm11

theorem oddPre_col1_last (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (oddNext m (m - 1) 1).1 (oddNext m (m - 1) 1).2 = (m - 1, 1) := by
  rw [oddNext_col1_last m hm11]
  exact oddPre_two_one m hm11

theorem oddPre_high_low (m y z : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hz2 : 2 ≤ z) (hzk : z < m / 2 + 1) (hylast : y + 1 < m) :
    oddPre m (oddNext m y z).1 (oddNext m y z).2 = (y, z) := by
  rw [oddNext_high_low m y z hm11 hyk hz2 hzk hylast]
  have h := oddPre_high_low_image m (y + 1) z hm11 (by omega) (by omega) hz2 (by omega)
  have hy' : y + 1 - 1 = y := by omega
  simpa [hy'] using h

theorem oddPre_last_low (m z : Nat) (hm11 : 11 ≤ m) (hz2 : 2 ≤ z) (hzk : z < m / 2 + 1) :
    oddPre m (oddNext m (m - 1) z).1 (oddNext m (m - 1) z).2 = (m - 1, z) := by
  rw [oddNext_last_low m z hm11 hz2 hzk]
  have h := oddPre_row0_image m (z + 1) hm11 (by omega) (by omega)
  have hz' : z + 1 - 1 = z := by omega
  simpa [hz'] using h

theorem oddPre_last_k (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (oddNext m (m - 1) (m / 2 + 1)).1 (oddNext m (m - 1) (m / 2 + 1)).2 =
      (m - 1, m / 2 + 1) := by
  rw [oddNext_last_k m hm11]
  exact oddPre_h_last m hm11

theorem oddPre_last_high (m z : Nat) (hm11 : 11 ≤ m) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddPre m (oddNext m (m - 1) z).1 (oddNext m (m - 1) z).2 = (m - 1, z) := by
  rw [oddNext_last_high m z hm11 hzk hzlast]
  by_cases hlast : z + 1 = m - 1
  · have hz : z = m - 2 := by omega
    subst hz
    have : m - 2 + 1 = m - 1 := by omega
    rw [this]
    have h := oddPre_last_row_col1 m hm11
    have : m - 2 = m - 1 - 1 := by omega
    -- last row col1 returns (m-1, m-2)
    simpa using h
  · have h := oddPre_last_high_image m (z + 1) hm11 (by omega) (by omega) hlast
    have hz' : z + 1 - 1 = z := by omega
    simpa [hz'] using h

theorem oddPre_last_last (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (oddNext m (m - 1) (m - 1)).1 (oddNext m (m - 1) (m - 1)).2 = (m - 1, m - 1) := by
  rw [oddNext_last_last m hm11]
  exact oddPre_row0_two m

theorem oddPre_h_col (m b : Nat) (hm11 : 11 ≤ m) (hb : m / 2 + 1 ≤ b) (hblast : b + 1 < m) :
    oddPre m (m / 2) b = (b, m / 2 + 1) := by
  by_cases hbk : b = m / 2 + 1
  · subst hbk
    exact oddPre_h_k m hm11
  · exact oddPre_h_high m b hm11 (by omega) hblast

theorem oddPre_high_k (m y : Nat) (hm11 : 11 ≤ m) (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) :
    oddPre m (oddNext m y (m / 2 + 1)).1 (oddNext m y (m / 2 + 1)).2 = (y, m / 2 + 1) := by
  rw [oddNext_high_k m y hm11 hyk hylast]
  exact oddPre_h_col m y hm11 hyk hylast

theorem oddPre_high_lastcol (m y : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) :
    oddPre m (oddNext m y (m - 1)).1 (oddNext m y (m - 1)).2 = (y, m - 1) := by
  rw [oddNext_high_lastcol m y hm11 hyk hylast]
  have h := oddPre_one_image m (y + 1) hm11 (by omega) (by omega)
  have hy' : y + 1 - 1 = y := by omega
  simpa [hy'] using h

theorem oddPre_high_hi (m y z : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddPre m (oddNext m y z).1 (oddNext m y z).2 = (y, z) := by
  rw [oddNext_high_hi m y z hm11 hyk hylast hzk hzlast]
  by_cases hyl : y + 1 = m - 1
  · have hy : y = m - 2 := by omega
    subst hy
    by_cases hz2 : m - z = 2
    · have hz : z = m - 2 := by omega
      subst hz
      have hrow : m - (m - 2) = 2 := by omega
      have hcol : m - 2 + 1 = m - 1 := by omega
      rw [hrow, hcol]
      exact oddPre_two_last m hm11
    · have hcol : m - 2 + 1 = m - 1 := by omega
      rw [hcol]
      have h := oddPre_penult_col m (m - z) hm11 (by omega) (by omega)
      have hz' : m - (m - z) = z := by omega
      simpa [hz'] using h
  · by_cases hz2 : m - z = 2
    · have hz : z = m - 2 := by omega
      subst hz
      have hrow : m - (m - 2) = 2 := by omega
      rw [hrow]
      have h := oddPre_two_high m (y + 1) hm11 (by omega) (by omega)
      have hy' : y + 1 - 1 = y := by omega
      simpa [hy'] using h
    · have h := oddPre_high_hi_image m (m - z) (y + 1) hm11 (by omega) (by omega) (by omega) (by omega)
        (by intro h; omega)
      have hy' : y + 1 - 1 = y := by omega
      have hz' : m - (m - z) = z := by omega
      simpa [hy', hz'] using h

theorem oddPre_lastcol_low (m y : Nat) (hm11 : 11 ≤ m) (hy1 : 1 ≤ y) (hyhalf : y ≤ m / 2 - 1) :
    oddPre m (oddNext m y (m - 1)).1 (oddNext m y (m - 1)).2 = (y, m - 1) := by
  rw [oddNext_lastcol_low m y hm11 hy1 hyhalf]
  have h := oddPre_two_low m (y + 1) hm11 (by omega) (by omega)
  have hy' : y + 1 - 1 = y := by omega
  simpa [hy'] using h

theorem oddPre_lastcol_half (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (oddNext m (m / 2) (m - 1)).1 (oddNext m (m / 2) (m - 1)).2 = (m / 2, m - 1) := by
  rw [oddNext_lastcol_half m hm11]
  exact oddPre_one_k m hm11

theorem odd_half_succ (m : Nat) (hodd : m % 2 = 1) : m - m / 2 = m / 2 + 1 := by
  omega

theorem oddPre_y1_low (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    oddPre m (oddNext m 1 z).1 (oddNext m 1 z).2 = (1, z) := by
  rw [oddNext_y1_low m z hm11 hz2 hzlo]
  have hb0 : m - z ≠ 0 := by omega
  have hb1 : m - z ≠ 1 := by omega
  have hzlt : z < m / 2 := Nat.lt_of_le_pred (by omega) hzlo
  have hhalf := odd_half_succ m hodd
  have hlo : m / 2 + 2 ≤ m - z := by omega
  have hbk : m / 2 + 1 ≤ m - z := by omega
  have hba : m - z ≤ m - 1 := by omega
  have hpen : ¬ (m - 1 = m - 1 ∧ m - z = m / 2 + 1) := by
    intro h
    omega
  have hkk : ¬ (m - 1 = m / 2 + 1 ∧ m - z = m / 2 + 1) := by omega
  have h := oddPre_high_diag m (m - 1) (m - z) hm11
    (by omega) hb0 (by omega) hb1 (by omega) hbk hba hpen (by omega) hkk
  have hy : m - (m - 1) = 1 := by omega
  have hz' : m - (m - z) = z := by omega
  simpa [hy, hz'] using h

theorem oddPre_y1_hi (m z : Nat) (hm11 : 11 ≤ m) (hzlo : m / 2 ≤ z) (hzhi : z ≤ m / 2 + 1) :
    oddPre m (oddNext m 1 z).1 (oddNext m 1 z).2 = (1, z) := by
  rw [oddNext_y1_hi m z hm11 hzlo hzhi]
  have h := oddPre_k_y1 m (z + 2) hm11 (by omega)
  have hz' : z + 2 - 2 = z := by omega
  simpa [hz'] using h

theorem oddPre_y1_rest (m z : Nat) (hm11 : 11 ≤ m) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddPre m (oddNext m 1 z).1 (oddNext m 1 z).2 = (1, z) := by
  rw [oddNext_y1_rest m z hm11 hzk hzlast]
  have h := oddPre_col2 m (m - z + 1) hm11 (by omega) (by omega)
  have hz' : m - (m - z + 1) + 1 = z := by omega
  simpa [hz'] using h

theorem oddPre_y1_last (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (oddNext m 1 (m - 1)).1 (oddNext m 1 (m - 1)).2 = (1, m - 1) := by
  rw [oddNext_y1_last m hm11]
  have h := oddPre_two_low m 2 hm11 (by omega) (by omega)
  simpa using h

theorem oddPre_mid_k (m y : Nat) (hm11 : 11 ≤ m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    oddPre m (oddNext m y (m / 2 + 1)).1 (oddNext m y (m / 2 + 1)).2 = (y, m / 2 + 1) := by
  rw [oddNext_mid_k m y hm11 hy2 hyh]
  exact oddPre_k_mid m y hm11 hy2 hyh

theorem oddPre_mid_half (m y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    oddPre m (oddNext m y (m / 2)).1 (oddNext m y (m / 2)).2 = (y, m / 2) := by
  rw [oddNext_mid_half m y hm11 hy2 hyh]
  have hhalf := odd_half_succ m hodd
  by_cases hyeq : y = m / 2
  · subst hyeq
    rw [hhalf]
    exact oddPre_k_k m hm11
  · have hak : m / 2 + 1 ≤ m - y := by omega
    have hpen : ¬ (m - y = m - 1 ∧ m / 2 + 1 = m / 2 + 1) := by omega
    have hkk : ¬ (m - y = m / 2 + 1 ∧ m / 2 + 1 = m / 2 + 1) := by omega
    have h := oddPre_high_diag m (m - y) (m / 2 + 1) hm11
      (by omega) (by omega) (by omega) (by omega) hak (by omega) (by omega) hpen (by omega) hkk
    have hy' : m - (m - y) = y := by omega
    have hz' : m - (m / 2 + 1) = m / 2 := by omega
    simpa [hy', hz'] using h

theorem oddPre_mid_hi (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hyhalf : y ≤ m / 2 - 1) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddPre m (oddNext m y z).1 (oddNext m y z).2 = (y, z) := by
  rw [oddNext_mid_hi m y z hm11 hy2 hyhalf hzk hzlast]
  have hhalf := odd_half_succ m hodd
  have h := oddPre_mid_low_image m (m - z + 1) (y + 1) hm11
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hy' : y + 1 - 1 = y := by omega
  have hz' : m - (m - z + 1) + 1 = z := by omega
  simpa [hy', hz'] using h

theorem oddPre_half_hi (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddPre m (oddNext m (m / 2) z).1 (oddNext m (m / 2) z).2 = (m / 2, z) := by
  rw [oddNext_half_hi m z hm11 hzk hzlast]
  have hhalf := odd_half_succ m hodd
  have h := oddPre_half_hi_image m (m - z) hm11 (by omega) (by omega)
  have hz' : m - (m - z) = z := by omega
  simpa [hz'] using h

theorem oddPre_mid_low (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    oddPre m (oddNext m y z).1 (oddNext m y z).2 = (y, z) := by
  rw [oddNext_mid_low m y z hm11 hy2 hyk hz2 hzlo]
  have hhalf := odd_half_succ m hodd
  by_cases hyz : y ≤ z
  · simp [hyz]
    have hak : m / 2 + 1 ≤ m - y := by omega
    have hbk : m / 2 + 1 ≤ m - z := by omega
    have hle : m - z ≤ m - y := by omega
    have hpen : ¬ (m - y = m - 1 ∧ m - z = m / 2 + 1) := by omega
    have hkk : ¬ (m - y = m / 2 + 1 ∧ m - z = m / 2 + 1) := by omega
    have h := oddPre_high_diag m (m - y) (m - z) hm11
      (by omega) (by omega) (by omega) (by omega) hak hbk hle hpen (by omega) hkk
    have hy' : m - (m - y) = y := by omega
    have hz' : m - (m - z) = z := by omega
    simpa [hy', hz'] using h
  · simp [hyz]
    have hlt : m - y + 1 < m - z + 1 := by omega
    have hak : m / 2 + 1 ≤ m - y + 1 := by omega
    have hbk : m / 2 + 1 ≤ m - z + 1 := by omega
    have hnk : m - y + 1 ≠ m / 2 + 1 := by omega
    have hpen : ¬ (m - y + 1 = m - 1 ∧ m - z + 1 = m / 2 + 1) := by omega
    have hkk : ¬ (m - y + 1 = m / 2 + 1 ∧ m - z + 1 = m / 2 + 1) := by omega
    have h := oddPre_high_off m (m - y + 1) (m - z + 1) hm11
      hak (by omega) hbk (by omega) hlt hkk hpen hnk
    have hy' : m - (m - y + 1) + 1 = y := by omega
    have hz' : m - (m - z + 1) + 1 = z := by omega
    simpa [hy', hz'] using h

theorem oddPre_oddNext (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy : y < m) (hz : z < m) :
    oddPre m (oddNext m y z).1 (oddNext m y z).2 = (y, z) := by
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hz0 : z = 0
    · subst hz0; exact oddPre_origin m
    · exact oddPre_row0 m z hz0
  · by_cases hz0 : z = 0
    · subst hz0
      by_cases hyk : y < m / 2 + 1
      · exact oddPre_col0_low m y hy0 hyk
      · by_cases hylast : y + 1 < m
        · exact oddPre_col0_high m y hm11 hy0 hyk hylast
        · have : y = m - 1 := by omega
          subst this
          exact oddPre_col0_last m hm11
    · by_cases hy1 : y = 1
      · subst hy1
        by_cases hz1 : z = 1
        · subst hz1; exact oddPre_one_one m hm11
        · by_cases hzlo : z ≤ m / 2 - 1
          · exact oddPre_y1_low m z hm11 hodd (by omega) hzlo
          · by_cases hzhi : z ≤ m / 2 + 1
            · exact oddPre_y1_hi m z hm11 (by omega) hzhi
            · by_cases hzlast : z + 1 < m
              · exact oddPre_y1_rest m z hm11 (by omega) hzlast
              · have : z = m - 1 := by omega
                subst this
                exact oddPre_y1_last m hm11
      · by_cases hz1 : z = 1
        · subst hz1
          by_cases hyk : y ≤ m / 2 + 1
          · exact oddPre_col1_low m y hm11 (by omega) hyk
          · by_cases hylow : y + 2 < m
            · exact oddPre_col1_mid m y hm11 (by omega) hylow
            · by_cases hylast : y + 1 < m
              · have : y = m - 2 := by omega
                subst this
                exact oddPre_col1_penult m hm11
              · have : y = m - 1 := by omega
                subst this
                exact oddPre_col1_last m hm11
        · by_cases hylastrow : y = m - 1
          · subst hylastrow
            by_cases hzk : z < m / 2 + 1
            · exact oddPre_last_low m z hm11 (by omega) hzk
            · by_cases hzk' : z = m / 2 + 1
              · subst hzk'; exact oddPre_last_k m hm11
              · by_cases hzlast : z + 1 < m
                · exact oddPre_last_high m z hm11 (by omega) hzlast
                · have : z = m - 1 := by omega
                  subst this
                  exact oddPre_last_last m hm11
          · by_cases hyhigh : m / 2 + 1 ≤ y
            · by_cases hzlow : z < m / 2 + 1
              · exact oddPre_high_low m y z hm11 hyhigh (by omega) hzlow (by omega)
              · by_cases hzk : z = m / 2 + 1
                · subst hzk; exact oddPre_high_k m y hm11 hyhigh (by omega)
                · by_cases hzlast : z = m - 1
                  · subst hzlast; exact oddPre_high_lastcol m y hm11 hyhigh (by omega)
                  · exact oddPre_high_hi m y z hm11 hyhigh (by omega) (by omega) (by omega)
            · by_cases hzlastcol : z = m - 1
              · subst hzlastcol
                by_cases hyhalf : y ≤ m / 2 - 1
                · exact oddPre_lastcol_low m y hm11 (by omega) hyhalf
                · have : y = m / 2 := by omega
                  subst this
                  exact oddPre_lastcol_half m hm11
              · by_cases hzk : z = m / 2 + 1
                · subst hzk; exact oddPre_mid_k m y hm11 (by omega) (by omega)
                · by_cases hzhalf : z = m / 2
                  · subst hzhalf; exact oddPre_mid_half m y hm11 hodd (by omega) (by omega)
                  · by_cases hzhi : m / 2 + 2 ≤ z
                    · by_cases hyhalf : y ≤ m / 2 - 1
                      · exact oddPre_mid_hi m y z hm11 hodd (by omega) hyhalf hzhi (by omega)
                      · have : y = m / 2 := by omega
                        subst this
                        exact oddPre_half_hi m z hm11 hodd hzhi (by omega)
                    · exact oddPre_mid_low m y z hm11 hodd (by omega) (by omega) (by omega) (by omega)

end KnuthEx225




