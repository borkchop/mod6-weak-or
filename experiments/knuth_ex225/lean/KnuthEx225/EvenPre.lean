/-
  Explicit inverse of the even section return map.
-/
import KnuthEx225.EvenRank

namespace KnuthEx225

/-- Preimage of `(a, b)` under the even return map. -/
def evenPre (m a b : Nat) : Nat × Nat :=
  if a = 0 then
    if b = 0 then (m - 1, 0)
    else if b = 1 then (0, 0)
    else if b ≤ m / 2 + 1 then (m - 1, b - 1)
    else (b - 1, 0)
  else if a = 1 then
    if b = 0 then (0, 1)
    else if b = 1 then (1, 0)
    else if b < m / 2 + 1 then (b, 0)
    else (b, m - 1)
  else if a = 2 then
    if b = 0 then (0, 2)
    else if b = 1 then (1, m - 1)
    else if b < m / 2 + 1 then (b, m - 1)
    else (b, m - 2)
  else if b = 0 then (0, a)
  else if b = 1 then (a - 1, 1)
  else if a ≤ m / 2 - 1 then
    if b ≤ m / 2 then (b, m - a + 1) else (b, m - a)
  else if a = m / 2 then
    if b ≤ m / 2 then (b, m - a + 1) else (1, b - 1)
  else if a = m / 2 + 1 then
    if b ≤ m / 2 then (b, m / 2)
    else if b ≤ a then (m - a, m - b) else (m - a + 1, m - b + 1)
  else if a ≤ m - 2 then
    if b ≤ m / 2 then (a - 1, b)
    else if b ≤ a then (m - a, m - b) else (m - a + 1, m - b + 1)
  else if b ≤ m / 2 then (m - 2, b)
  else (1, m - b)

/-- The explicit preimage is a right inverse of the even return map. -/
theorem evenNext_evenPre (m a b : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (ha : a < m) (hb : b < m) :
    evenNext m (evenPre m a b).1 (evenPre m a b).2 = (a, b) := by
  have hk : m / 2 + 1 < m := by omega
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0
      have hpre : evenPre m 0 0 = (m - 1, 0) := by unfold evenPre; simp
      rw [hpre]
      exact evenNext_col0_last m hm12 ▸ rfl
    · by_cases hb1 : b = 1
      · subst hb1
        have hpre : evenPre m 0 1 = (0, 0) := by unfold evenPre; simp
        rw [hpre]
        simp [evenNext]
      · by_cases hbk : b ≤ m / 2 + 1
        · have hpre : evenPre m 0 b = (m - 1, b - 1) := by unfold evenPre; simp [ hb0, hb1, hbk]
          rw [hpre]
          by_cases hb2 : b = 2
          · subst hb2
            have hy0 : m - 1 ≠ 0 := by omega
            have hz0 : ¬ (1 : Nat) = 0 := by omega
            have hy1 : m - 1 ≠ 1 := by omega
            have hylast : ¬ m - 1 + 1 < m := by omega
            simp [evenNext, hy0, hz0, hy1, hylast]
          · have hb3 : 3 ≤ b := by omega
            have hz1 : 1 ≤ b - 1 := by omega
            have hzk : b - 1 < m / 2 + 1 := by omega
            have hzne : b - 1 ≠ 1 := by omega
            rw [evenNext_last_row_low m (b - 1) hm12 hz1 hzk hzne]
            simp; omega
        · have hpre : evenPre m 0 b = (b - 1, 0) := by unfold evenPre; simp [ hb0, hb1, hbk]
          rw [hpre]
          have hy0 : b - 1 ≠ 0 := by omega
          have hyk : ¬ b - 1 < m / 2 + 1 := by omega
          have hylast : b - 1 + 1 < m := by omega
          rw [evenNext_col0_high m (b - 1) hy0 hyk hylast]
          simp; omega
  · by_cases ha1 : a = 1
    · subst ha1
      by_cases hb0 : b = 0
      · subst hb0
        have hpre : evenPre m 1 0 = (0, 1) := by unfold evenPre; simp
        rw [hpre]
        simp [evenNext]
      · by_cases hb1 : b = 1
        · subst hb1
          have hpre : evenPre m 1 1 = (1, 0) := by unfold evenPre; simp
          rw [hpre]
          have hy0 : ¬ (1 : Nat) = 0 := by omega
          have hyk : 1 < m / 2 + 1 := by omega
          rw [evenNext_col0_low m 1 hy0 hyk]
        · by_cases hbk : b < m / 2 + 1
          · have hpre : evenPre m 1 b = (b, 0) := by unfold evenPre; simp [ ha0, hb0, hb1, hbk]
            rw [hpre]
            have hy0 : b ≠ 0 := by omega
            rw [evenNext_col0_low m b hy0 hbk]
          · have hpre : evenPre m 1 b = (b, m - 1) := by
              unfold evenPre
              have ha1' : (1 : Nat) = 1 := rfl
              rw [if_neg ha0, if_pos ha1', if_neg hb0, if_neg hb1, if_neg hbk]
            rw [hpre]
            have hyk : m / 2 + 1 ≤ b := by omega
            have hzk : m / 2 + 1 ≤ m - 1 := by omega
            have hzne : m - 1 ≠ 1 := by omega
            rw [evenNext_high_high m b (m - 1) hm12 hyk hzk hzne]
            have : m - (m - 1) = 1 := by omega
            simp [this]
    · by_cases ha2 : a = 2
      · subst ha2
        by_cases hb0 : b = 0
        · subst hb0
          have hpre : evenPre m 2 0 = (0, 2) := by unfold evenPre; simp
          rw [hpre]
          simp [evenNext]
        · by_cases hb1 : b = 1
          · subst hb1
            have hpre : evenPre m 2 1 = (1, m - 1) := by unfold evenPre; simp
            rw [hpre]
            have hy1 : 1 ≤ 1 := by omega
            have hyk : 1 < m / 2 + 1 := by omega
            rw [evenNext_lastcol m 1 hm12 hy1 hyk]
          · by_cases hbk : b < m / 2 + 1
            · have hpre : evenPre m 2 b = (b, m - 1) := by unfold evenPre; simp [ ha0, ha1, hb0, hb1, hbk]
              rw [hpre]
              have hy1 : 1 ≤ b := by omega
              rw [evenNext_lastcol m b hm12 hy1 hbk]
            · have hpre : evenPre m 2 b = (b, m - 2) := by unfold evenPre; simp [ ha0, ha1, hb0, hb1, hbk]
              rw [hpre]
              have hyk : m / 2 + 1 ≤ b := by omega
              have hzk : m / 2 + 1 ≤ m - 2 := by omega
              have hzne : m - 2 ≠ 1 := by omega
              rw [evenNext_high_high m b (m - 2) hm12 hyk hzk hzne]
              simp; try omega
      · -- a ≥ 3
        have ha3 : 3 ≤ a := by omega
        by_cases hb0 : b = 0
        · subst hb0
          have hpre : evenPre m a 0 = (0, a) := by unfold evenPre; simp [ ha0, ha1, ha2]
          rw [hpre]
          have hz0 : a ≠ 0 := ha0
          simp [evenNext, hz0]
        · by_cases hb1 : b = 1
          · subst hb1
            have hpre : evenPre m a 1 = (a - 1, 1) := by unfold evenPre; simp [ ha0, ha1, ha2, hb0]
            rw [hpre]
            have hy2 : 2 ≤ a - 1 := by omega
            have hylast : a - 1 + 1 < m := by omega
            rw [evenNext_col1 m (a - 1) hm12 hy2 hylast]
            simp; try omega
          · by_cases hale : a ≤ m / 2 - 1
            · by_cases hbk : b ≤ m / 2
              · have hale' : a ≤ m / 2 - 1 := by omega
                have hbk' : b ≤ m / 2 := by omega
                have hpre : evenPre m a b = (b, m - a + 1) := by
                  unfold evenPre; simp [ha0, ha1, ha2, hb0, hb1, hale', hbk']
                rw [hpre]
                -- image of mid/high formulas
                have hb2 : 2 ≤ b := by omega
                by_cases hbk' : b < m / 2 + 1
                · -- column m-a+1 is high because a ≤ k-2
                  have hcol : m / 2 + 1 ≤ m - a + 1 := by omega
                  have hzne : m - a + 1 ≠ 1 := by omega
                  have hyk : ¬ m / 2 + 1 ≤ b := by omega
                  -- row b < k, column high: mid-high return
                  have hb2' : 2 ≤ b := hb2
                  have hylow : b < m / 2 + 1 := hbk'
                  rw [evenNext_mid_hi m b (m - a + 1) hm12 hb2' hylow hcol hzne]
                  simp; try omega
                · have hyk : m / 2 + 1 ≤ b := by omega
                  have hzk : m / 2 + 1 ≤ m - a + 1 := by omega
                  have hzne : m - a + 1 ≠ 1 := by omega
                  rw [evenNext_high_high m b (m - a + 1) hm12 hyk hzk hzne]
                  simp; try omega
              · have hpre : evenPre m a b = (b, m - a) := by
                  unfold evenPre; simp [ ha0, ha1, ha2, hb0, hb1, hale, hbk]
                rw [hpre]
                have hyk : m / 2 + 1 ≤ b := by omega
                have hzk : m / 2 + 1 ≤ m - a := by omega
                have hzne : m - a ≠ 1 := by omega
                rw [evenNext_high_high m b (m - a) hm12 hyk hzk hzne]
                simp; try omega
            · by_cases haend : a = m / 2
              · subst haend
                by_cases hbk : b ≤ m / 2
                · have hpre : evenPre m (m / 2) b = (b, m - m / 2 + 1) := by
                    unfold evenPre
                    have ha0' : ¬ m / 2 = 0 := by omega
                    have ha1' : ¬ m / 2 = 1 := by omega
                    have ha2' : ¬ m / 2 = 2 := by omega
                    have hnot : ¬ m / 2 ≤ m / 2 - 1 := by omega
                    rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hnot, if_pos rfl, if_pos hbk]
                  rw [hpre]
                  have hcol : m - m / 2 + 1 = m / 2 + 1 := by omega
                  rw [hcol]
                  have hb2 : 2 ≤ b := by omega
                  have hylow : b < m / 2 + 1 := by omega
                  have hzk : m / 2 + 1 ≤ m / 2 + 1 := by omega
                  have hzne : m / 2 + 1 ≠ 1 := by omega
                  rw [evenNext_mid_hi m b (m / 2 + 1) hm12 hb2 hylow hzk hzne]
                  simp; omega
                · have hpre : evenPre m (m / 2) b = (1, b - 1) := by
                    unfold evenPre; simp [ ha0, ha1, ha2, hb0, hb1, hale, hbk]
                  rw [hpre]
                  have hzlo : m / 2 ≤ b - 1 := by omega
                  have hzhi : b - 1 + 1 < m := by omega
                  have hzne : b - 1 ≠ 1 := by omega
                  rw [evenNext_y1_hi m (b - 1) hm12 hzlo hzhi hzne]
                  simp; try omega
              · by_cases hak : a = m / 2 + 1
                · subst hak
                  by_cases hbk : b ≤ m / 2
                  · have hpre : evenPre m (m / 2 + 1) b = (b, m / 2) := by
                      unfold evenPre
                      have ha0' : ¬ m / 2 + 1 = 0 := by omega
                      have ha1' : ¬ m / 2 + 1 = 1 := by omega
                      have ha2' : ¬ m / 2 + 1 = 2 := by omega
                      have hale' : ¬ m / 2 + 1 ≤ m / 2 - 1 := by omega
                      have haend' : ¬ m / 2 + 1 = m / 2 := by omega
                      rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_pos rfl, if_pos hbk]
                    rw [hpre]
                    have hb2 : 2 ≤ b := by omega
                    have hylow : b < m / 2 + 1 := by omega
                    rw [evenNext_mid_k m b hm12 hb2 hylow]
                  · have hbhi : m / 2 + 1 ≤ b := by omega
                    by_cases hba : b ≤ m / 2 + 1
                    · have hpre : evenPre m (m / 2 + 1) b = (m - (m / 2 + 1), m - b) := by
                        unfold evenPre
                        have ha0' : ¬ m / 2 + 1 = 0 := by omega
                        have ha1' : ¬ m / 2 + 1 = 1 := by omega
                        have ha2' : ¬ m / 2 + 1 = 2 := by omega
                        have hale' : ¬ m / 2 + 1 ≤ m / 2 - 1 := by omega
                        have haend' : ¬ m / 2 + 1 = m / 2 := by omega
                        have hbhi : ¬ b ≤ m / 2 := hbk
                        rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_pos rfl, if_neg hbhi, if_pos hba]
                      rw [hpre]
                      have hy2 : 2 ≤ m - (m / 2 + 1) := by omega
                      have hyk : m - (m / 2 + 1) < m / 2 + 1 := by omega
                      have hz2 : 2 ≤ m - b := by omega
                      have hzlo : m - b ≤ m / 2 - 1 := by omega
                      have hyz : m - (m / 2 + 1) ≤ m - b := by omega
                      rw [evenNext_mid_low_le m (m - (m / 2 + 1)) (m - b) hm12 hy2 hyk hz2 hzlo hyz]
                      simp; try omega
                    · have hpre : evenPre m (m / 2 + 1) b = (m - (m / 2 + 1) + 1, m - b + 1) := by
                        unfold evenPre
                        have ha0' : ¬ m / 2 + 1 = 0 := by omega
                        have ha1' : ¬ m / 2 + 1 = 1 := by omega
                        have ha2' : ¬ m / 2 + 1 = 2 := by omega
                        have hale' : ¬ m / 2 + 1 ≤ m / 2 - 1 := by omega
                        have haend' : ¬ m / 2 + 1 = m / 2 := by omega
                        have hbhi : ¬ b ≤ m / 2 := hbk
                        rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_pos rfl, if_neg hbhi, if_neg hba]
                      rw [hpre]
                      have hy2 : 2 ≤ m - (m / 2 + 1) + 1 := by omega
                      have hyk : m - (m / 2 + 1) + 1 < m / 2 + 1 := by omega
                      have hz2 : 2 ≤ m - b + 1 := by omega
                      have hzlo : m - b + 1 ≤ m / 2 - 1 := by omega
                      have hyz : ¬ m - (m / 2 + 1) + 1 ≤ m - b + 1 := by omega
                      rw [evenNext_mid_low_gt m (m - (m / 2 + 1) + 1) (m - b + 1) hm12 hy2 hyk hz2 hzlo hyz]
                      simp; try omega
                · by_cases ham : a ≤ m - 2
                  · have hak' : m / 2 + 1 < a := by omega
                    by_cases hbk : b ≤ m / 2
                    · have hpre : evenPre m a b = (a - 1, b) := by
                        unfold evenPre
                        have hale' : ¬ a ≤ m / 2 - 1 := hale
                        have haend' : ¬ a = m / 2 := haend
                        have hak' : ¬ a = m / 2 + 1 := by omega
                        rw [if_neg ha0, if_neg ha1, if_neg ha2, if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_neg hak', if_pos ham, if_pos hbk]
                      rw [hpre]
                      have hyk : m / 2 + 1 ≤ a - 1 := by omega
                      have hylast : a - 1 + 1 < m := by omega
                      have hz1 : 1 ≤ b := by omega
                      have hzk : b < m / 2 + 1 := by omega
                      have hzne : b ≠ 1 := hb1
                      rw [evenNext_high_low m (a - 1) b hyk hylast hz1 hzk hzne]
                      simp; try omega
                    · have hbhi : m / 2 + 1 ≤ b := by omega
                      by_cases hba : b ≤ a
                      · have hpre : evenPre m a b = (m - a, m - b) := by
                          unfold evenPre; simp [ ha0, ha1, ha2, hb0, hb1, hale, haend, ham, hbk, hba]
                        rw [hpre]
                        have hy2 : 2 ≤ m - a := by omega
                        have hyk : m - a < m / 2 + 1 := by omega
                        have hz2 : 2 ≤ m - b := by omega
                        have hzlo : m - b ≤ m / 2 - 1 := by omega
                        have hyz : m - a ≤ m - b := by omega
                        rw [evenNext_mid_low_le m (m - a) (m - b) hm12 hy2 hyk hz2 hzlo hyz]
                        simp; try omega
                      · have hpre : evenPre m a b = (m - a + 1, m - b + 1) := by
                          unfold evenPre; simp [ ha0, ha1, ha2, hb0, hb1, hale, haend, ham, hbk, hba]
                        rw [hpre]
                        have hy2 : 2 ≤ m - a + 1 := by omega
                        have hyk : m - a + 1 < m / 2 + 1 := by omega
                        have hz2 : 2 ≤ m - b + 1 := by omega
                        have hzlo : m - b + 1 ≤ m / 2 - 1 := by omega
                        have hyz : ¬ m - a + 1 ≤ m - b + 1 := by omega
                        rw [evenNext_mid_low_gt m (m - a + 1) (m - b + 1) hm12 hy2 hyk hz2 hzlo hyz]
                        simp; try omega
                  · have haend' : a = m - 1 := by omega
                    subst haend'
                    by_cases hbk : b ≤ m / 2
                    · have hpre : evenPre m (m - 1) b = (m - 2, b) := by
                        unfold evenPre
                        have ha0' : ¬ m - 1 = 0 := by omega
                        have ha1' : ¬ m - 1 = 1 := by omega
                        have ha2' : ¬ m - 1 = 2 := by omega
                        have hale' : ¬ m - 1 ≤ m / 2 - 1 := by omega
                        have haend' : ¬ m - 1 = m / 2 := by omega
                        have hak' : ¬ m - 1 = m / 2 + 1 := by omega
                        have ham' : ¬ m - 1 ≤ m - 2 := by omega
                        rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_neg hak', if_neg ham', if_pos hbk]
                      rw [hpre]
                      have hyk : m / 2 + 1 ≤ m - 2 := by omega
                      have hylast : m - 2 + 1 < m := by omega
                      have hz1 : 1 ≤ b := by omega
                      have hzk : b < m / 2 + 1 := by omega
                      have hzne : b ≠ 1 := hb1
                      rw [evenNext_high_low m (m - 2) b hyk hylast hz1 hzk hzne]
                      simp; try omega
                    · have hpre : evenPre m (m - 1) b = (1, m - b) := by
                        unfold evenPre
                        have ha0' : ¬ m - 1 = 0 := by omega
                        have ha1' : ¬ m - 1 = 1 := by omega
                        have ha2' : ¬ m - 1 = 2 := by omega
                        have hale' : ¬ m - 1 ≤ m / 2 - 1 := by omega
                        have haend' : ¬ m - 1 = m / 2 := by omega
                        have hak' : ¬ m - 1 = m / 2 + 1 := by omega
                        have ham' : ¬ m - 1 ≤ m - 2 := by omega
                        rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_neg hak', if_neg ham', if_neg hbk]
                      rw [hpre]
                      by_cases hblast : b = m - 1
                      · subst hblast
                        have : m - (m - 1) = 1 := by omega
                        simp [this]
                        exact evenNext_one_one m hm12
                      · have hz2 : 2 ≤ m - b := by omega
                        have hzlo : m - b ≤ m / 2 - 1 := by omega
                        rw [evenNext_y1_low m (m - b) hm12 hz2 hzlo]
                        simp; try omega



theorem evenPre_bounds (m a b : Nat) (hm12 : 12 ≤ m) (ha : a < m) (hb : b < m) :
    (evenPre m a b).1 < m ∧ (evenPre m a b).2 < m := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0; simp [evenPre]; omega
    · by_cases hb1 : b = 1
      · subst hb1; simp [evenPre]; omega
      · by_cases hbk : b ≤ m / 2 + 1
        · have hpre : evenPre m 0 b = (m - 1, b - 1) := by unfold evenPre; simp [hb0, hb1, hbk]
          simp [hpre]; omega
        · have hpre : evenPre m 0 b = (b - 1, 0) := by unfold evenPre; simp [hb0, hb1, hbk]
          simp [hpre]; omega
  · by_cases ha1 : a = 1
    · subst ha1
      by_cases hb0 : b = 0
      · subst hb0; simp [evenPre]; omega
      · by_cases hb1 : b = 1
        · subst hb1; simp [evenPre]; omega
        · by_cases hbk : b < m / 2 + 1
          · have hpre : evenPre m 1 b = (b, 0) := by unfold evenPre; simp [ha0, hb0, hb1, hbk]
            simp [hpre]; omega
          · have hpre : evenPre m 1 b = (b, m - 1) := by
              unfold evenPre
              rw [if_neg ha0, if_pos rfl, if_neg hb0, if_neg hb1, if_neg hbk]
            simp [hpre]; omega
    · by_cases ha2 : a = 2
      · subst ha2
        by_cases hb0 : b = 0
        · subst hb0; simp [evenPre]; omega
        · by_cases hb1 : b = 1
          · subst hb1; simp [evenPre]; omega
          · by_cases hbk : b < m / 2 + 1
            · have hpre : evenPre m 2 b = (b, m - 1) := by unfold evenPre; simp [ha0, ha1, hb0, hb1, hbk]
              simp [hpre]; omega
            · have hpre : evenPre m 2 b = (b, m - 2) := by unfold evenPre; simp [ha0, ha1, hb0, hb1, hbk]
              simp [hpre]; omega
      · have ha3 : 3 ≤ a := by omega
        by_cases hb0 : b = 0
        · subst hb0
          have hpre : evenPre m a 0 = (0, a) := by unfold evenPre; simp [ha0, ha1, ha2]
          simp [hpre]; omega
        · by_cases hb1 : b = 1
          · subst hb1
            have hpre : evenPre m a 1 = (a - 1, 1) := by unfold evenPre; simp [ha0, ha1, ha2, hb0]
            simp [hpre]; omega
          · -- remaining branches all return coordinates visibly below m
            by_cases hale : a ≤ m / 2 - 1
            · by_cases hbk : b ≤ m / 2
              · have hpre : evenPre m a b = (b, m - a + 1) := by
                  unfold evenPre; simp [ha0, ha1, ha2, hb0, hb1, hale, hbk]
                simp [hpre]; omega
              · have hpre : evenPre m a b = (b, m - a) := by
                  unfold evenPre; simp [ha0, ha1, ha2, hb0, hb1, hale, hbk]
                simp [hpre]; omega
            · by_cases haend : a = m / 2
              · subst haend
                by_cases hbk : b ≤ m / 2
                · have hpre : evenPre m (m / 2) b = (b, m - m / 2 + 1) := by
                    unfold evenPre
                    have ha0' : ¬ m / 2 = 0 := by omega
                    have ha1' : ¬ m / 2 = 1 := by omega
                    have ha2' : ¬ m / 2 = 2 := by omega
                    have hnot : ¬ m / 2 ≤ m / 2 - 1 := by omega
                    rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hnot, if_pos rfl, if_pos hbk]
                  simp [hpre]; omega
                · have hpre : evenPre m (m / 2) b = (1, b - 1) := by
                    unfold evenPre
                    have ha0' : ¬ m / 2 = 0 := by omega
                    have ha1' : ¬ m / 2 = 1 := by omega
                    have ha2' : ¬ m / 2 = 2 := by omega
                    have hnot : ¬ m / 2 ≤ m / 2 - 1 := by omega
                    rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hnot, if_pos rfl, if_neg hbk]
                  simp [hpre]; omega
              · by_cases hak : a = m / 2 + 1
                · subst hak
                  by_cases hbk : b ≤ m / 2
                  · have hpre : evenPre m (m / 2 + 1) b = (b, m / 2) := by
                      unfold evenPre
                      have ha0' : ¬ m / 2 + 1 = 0 := by omega
                      have ha1' : ¬ m / 2 + 1 = 1 := by omega
                      have ha2' : ¬ m / 2 + 1 = 2 := by omega
                      have hale' : ¬ m / 2 + 1 ≤ m / 2 - 1 := by omega
                      have haend' : ¬ m / 2 + 1 = m / 2 := by omega
                      rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_pos rfl, if_pos hbk]
                    simp [hpre]; omega
                  · by_cases hba : b ≤ m / 2 + 1
                    · have hpre : evenPre m (m / 2 + 1) b = (m - (m / 2 + 1), m - b) := by
                        unfold evenPre
                        have ha0' : ¬ m / 2 + 1 = 0 := by omega
                        have ha1' : ¬ m / 2 + 1 = 1 := by omega
                        have ha2' : ¬ m / 2 + 1 = 2 := by omega
                        have hale' : ¬ m / 2 + 1 ≤ m / 2 - 1 := by omega
                        have haend' : ¬ m / 2 + 1 = m / 2 := by omega
                        have hbhi : ¬ b ≤ m / 2 := hbk
                        rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_pos rfl, if_neg hbhi, if_pos hba]
                      simp [hpre]; omega
                    · have hpre : evenPre m (m / 2 + 1) b = (m - (m / 2 + 1) + 1, m - b + 1) := by
                        unfold evenPre
                        have ha0' : ¬ m / 2 + 1 = 0 := by omega
                        have ha1' : ¬ m / 2 + 1 = 1 := by omega
                        have ha2' : ¬ m / 2 + 1 = 2 := by omega
                        have hale' : ¬ m / 2 + 1 ≤ m / 2 - 1 := by omega
                        have haend' : ¬ m / 2 + 1 = m / 2 := by omega
                        have hbhi : ¬ b ≤ m / 2 := hbk
                        rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_pos rfl, if_neg hbhi, if_neg hba]
                      simp [hpre]; omega
                · by_cases ham : a ≤ m - 2
                  · by_cases hbk : b ≤ m / 2
                    · have hpre : evenPre m a b = (a - 1, b) := by
                        unfold evenPre
                        have hale' : ¬ a ≤ m / 2 - 1 := hale
                        have haend' : ¬ a = m / 2 := haend
                        have hak' : ¬ a = m / 2 + 1 := hak
                        rw [if_neg ha0, if_neg ha1, if_neg ha2, if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_neg hak', if_pos ham, if_pos hbk]
                      simp [hpre]; omega
                    · by_cases hba : b ≤ a
                      · have hpre : evenPre m a b = (m - a, m - b) := by
                          unfold evenPre
                          have hale' : ¬ a ≤ m / 2 - 1 := hale
                          have haend' : ¬ a = m / 2 := haend
                          have hak' : ¬ a = m / 2 + 1 := hak
                          rw [if_neg ha0, if_neg ha1, if_neg ha2, if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_neg hak', if_pos ham, if_neg hbk, if_pos hba]
                        simp [hpre]; omega
                      · have hpre : evenPre m a b = (m - a + 1, m - b + 1) := by
                          unfold evenPre
                          have hale' : ¬ a ≤ m / 2 - 1 := hale
                          have haend' : ¬ a = m / 2 := haend
                          have hak' : ¬ a = m / 2 + 1 := hak
                          rw [if_neg ha0, if_neg ha1, if_neg ha2, if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_neg hak', if_pos ham, if_neg hbk, if_neg hba]
                        simp [hpre]; omega
                  · have hae : a = m - 1 := by omega
                    subst hae
                    by_cases hbk : b ≤ m / 2
                    · have hpre : evenPre m (m - 1) b = (m - 2, b) := by
                        unfold evenPre
                        have ha0' : ¬ m - 1 = 0 := by omega
                        have ha1' : ¬ m - 1 = 1 := by omega
                        have ha2' : ¬ m - 1 = 2 := by omega
                        have hale' : ¬ m - 1 ≤ m / 2 - 1 := by omega
                        have haend' : ¬ m - 1 = m / 2 := by omega
                        have hak' : ¬ m - 1 = m / 2 + 1 := by omega
                        have ham' : ¬ m - 1 ≤ m - 2 := by omega
                        rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_neg hak', if_neg ham', if_pos hbk]
                      simp [hpre]; omega
                    · have hpre : evenPre m (m - 1) b = (1, m - b) := by
                        unfold evenPre
                        have ha0' : ¬ m - 1 = 0 := by omega
                        have ha1' : ¬ m - 1 = 1 := by omega
                        have ha2' : ¬ m - 1 = 2 := by omega
                        have hale' : ¬ m - 1 ≤ m / 2 - 1 := by omega
                        have haend' : ¬ m - 1 = m / 2 := by omega
                        have hak' : ¬ m - 1 = m / 2 + 1 := by omega
                        have ham' : ¬ m - 1 ≤ m - 2 := by omega
                        rw [if_neg ha0', if_neg ha1', if_neg ha2', if_neg hb0, if_neg hb1, if_neg hale', if_neg haend', if_neg hak', if_neg ham', if_neg hbk]
                      simp [hpre]; omega

theorem evenNext_surjective (m a b : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (ha : a < m) (hb : b < m) :
    ∃ y z, y < m ∧ z < m ∧ evenNext m y z = (a, b) := by
  have hbnd := evenPre_bounds m a b hm12 ha hb
  exact ⟨(evenPre m a b).1, (evenPre m a b).2, hbnd.1, hbnd.2,
    evenNext_evenPre m a b hm12 heven ha hb⟩

theorem evenPre_00 (m : Nat) : evenPre m 0 0 = (m - 1, 0) := by
  simp [evenPre]

theorem evenPre_01 (m : Nat) : evenPre m 0 1 = (0, 0) := by
  simp [evenPre]

theorem evenPre_0_low (m b : Nat) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbk : b ≤ m / 2 + 1) :
    evenPre m 0 b = (m - 1, b - 1) := by
  unfold evenPre
  rw [ite_eq_left rfl, ite_eq_right hb0, ite_eq_right hb1, ite_eq_left hbk]

theorem evenPre_0_high (m b : Nat) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbk : ¬ b ≤ m / 2 + 1) :
    evenPre m 0 b = (b - 1, 0) := by
  unfold evenPre
  rw [ite_eq_left rfl, ite_eq_right hb0, ite_eq_right hb1, ite_eq_right hbk]

theorem evenPre_10 (m : Nat) : evenPre m 1 0 = (0, 1) := by
  simp [evenPre]

theorem evenPre_11 (m : Nat) : evenPre m 1 1 = (1, 0) := by
  simp [evenPre]

theorem evenPre_1_low (m b : Nat) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbk : b < m / 2 + 1) :
    evenPre m 1 b = (b, 0) := by
  have ha0 : ¬ (1 : Nat) = 0 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_left rfl, ite_eq_right hb0, ite_eq_right hb1, ite_eq_left hbk]

theorem evenPre_1_high (m b : Nat) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbk : ¬ b < m / 2 + 1) :
    evenPre m 1 b = (b, m - 1) := by
  have ha0 : ¬ (1 : Nat) = 0 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_left rfl, ite_eq_right hb0, ite_eq_right hb1, ite_eq_right hbk]

theorem evenPre_20 (m : Nat) : evenPre m 2 0 = (0, 2) := by
  simp [evenPre]

theorem evenPre_21 (m : Nat) : evenPre m 2 1 = (1, m - 1) := by
  simp [evenPre]

theorem evenPre_2_low (m b : Nat) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbk : b < m / 2 + 1) :
    evenPre m 2 b = (b, m - 1) := by
  have ha0 : ¬ (2 : Nat) = 0 := by omega
  have ha1 : ¬ (2 : Nat) = 1 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_left rfl, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_left hbk]

theorem evenPre_2_high (m b : Nat) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbk : ¬ b < m / 2 + 1) :
    evenPre m 2 b = (b, m - 2) := by
  have ha0 : ¬ (2 : Nat) = 0 := by omega
  have ha1 : ¬ (2 : Nat) = 1 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_left rfl, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hbk]

theorem evenPre_b0 (m a : Nat) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2) :
    evenPre m a 0 = (0, a) := by
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_left rfl]

theorem evenPre_b1 (m a : Nat) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2) :
    evenPre m a 1 = (a - 1, 1) := by
  have hb0 : ¬ (1 : Nat) = 0 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_left rfl]

theorem evenPre_row_lo_col_lo (m a b : Nat) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hale : a ≤ m / 2 - 1) (hbk : b ≤ m / 2) :
    evenPre m a b = (b, m - a + 1) := by
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_left hale, ite_eq_left hbk]

theorem evenPre_row_lo_col_hi (m a b : Nat) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hale : a ≤ m / 2 - 1) (hbk : ¬ b ≤ m / 2) :
    evenPre m a b = (b, m - a) := by
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_left hale, ite_eq_right hbk]

theorem evenPre_half_lo (m b : Nat) (hm12 : 12 ≤ m) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbk : b ≤ m / 2) :
    evenPre m (m / 2) b = (b, m - m / 2 + 1) := by
  have ha0 : m / 2 ≠ 0 := by omega
  have ha1 : m / 2 ≠ 1 := by omega
  have ha2 : m / 2 ≠ 2 := by omega
  have hale : ¬ m / 2 ≤ m / 2 - 1 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_left rfl, ite_eq_left hbk]

theorem evenPre_half_hi (m b : Nat) (hm12 : 12 ≤ m) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbk : ¬ b ≤ m / 2) :
    evenPre m (m / 2) b = (1, b - 1) := by
  have ha0 : m / 2 ≠ 0 := by omega
  have ha1 : m / 2 ≠ 1 := by omega
  have ha2 : m / 2 ≠ 2 := by omega
  have hale : ¬ m / 2 ≤ m / 2 - 1 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_left rfl, ite_eq_right hbk]

theorem evenPre_k_lo (m b : Nat) (hm12 : 12 ≤ m) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbk : b ≤ m / 2) :
    evenPre m (m / 2 + 1) b = (b, m / 2) := by
  have ha0 : m / 2 + 1 ≠ 0 := by omega
  have ha1 : m / 2 + 1 ≠ 1 := by omega
  have ha2 : m / 2 + 1 ≠ 2 := by omega
  have hale : ¬ m / 2 + 1 ≤ m / 2 - 1 := by omega
  have hae : ¬ m / 2 + 1 = m / 2 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_right hae, ite_eq_left rfl, ite_eq_left hbk]

theorem evenPre_k_mid (m b : Nat) (hm12 : 12 ≤ m) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbk : ¬ b ≤ m / 2) (hba : b ≤ m / 2 + 1) :
    evenPre m (m / 2 + 1) b = (m - (m / 2 + 1), m - b) := by
  have ha0 : m / 2 + 1 ≠ 0 := by omega
  have ha1 : m / 2 + 1 ≠ 1 := by omega
  have ha2 : m / 2 + 1 ≠ 2 := by omega
  have hale : ¬ m / 2 + 1 ≤ m / 2 - 1 := by omega
  have hae : ¬ m / 2 + 1 = m / 2 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_right hae, ite_eq_left rfl, ite_eq_right hbk, ite_eq_left hba]

theorem evenPre_k_hi (m b : Nat) (hm12 : 12 ≤ m) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbk : ¬ b ≤ m / 2) (hba : ¬ b ≤ m / 2 + 1) :
    evenPre m (m / 2 + 1) b = (m - (m / 2 + 1) + 1, m - b + 1) := by
  have ha0 : m / 2 + 1 ≠ 0 := by omega
  have ha1 : m / 2 + 1 ≠ 1 := by omega
  have ha2 : m / 2 + 1 ≠ 2 := by omega
  have hale : ¬ m / 2 + 1 ≤ m / 2 - 1 := by omega
  have hae : ¬ m / 2 + 1 = m / 2 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_right hae, ite_eq_left rfl, ite_eq_right hbk, ite_eq_right hba]

theorem evenPre_hi_lo (m a b : Nat) (hm12 : 12 ≤ m) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hale : ¬ a ≤ m / 2 - 1) (hae : ¬ a = m / 2)
    (hak : ¬ a = m / 2 + 1) (ham : a ≤ m - 2) (hbk : b ≤ m / 2) :
    evenPre m a b = (a - 1, b) := by
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_right hae, ite_eq_right hak, ite_eq_left ham, ite_eq_left hbk]

theorem evenPre_hi_mid (m a b : Nat) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hale : ¬ a ≤ m / 2 - 1) (hae : ¬ a = m / 2)
    (hak : ¬ a = m / 2 + 1) (ham : a ≤ m - 2) (hbk : ¬ b ≤ m / 2) (hba : b ≤ a) :
    evenPre m a b = (m - a, m - b) := by
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_right hae, ite_eq_right hak, ite_eq_left ham, ite_eq_right hbk,
    ite_eq_left hba]

theorem evenPre_hi_hi (m a b : Nat) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hale : ¬ a ≤ m / 2 - 1) (hae : ¬ a = m / 2)
    (hak : ¬ a = m / 2 + 1) (ham : a ≤ m - 2) (hbk : ¬ b ≤ m / 2) (hba : ¬ b ≤ a) :
    evenPre m a b = (m - a + 1, m - b + 1) := by
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_right hae, ite_eq_right hak, ite_eq_left ham, ite_eq_right hbk,
    ite_eq_right hba]

theorem evenPre_last_lo (m b : Nat) (hm12 : 12 ≤ m) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbk : b ≤ m / 2) :
    evenPre m (m - 1) b = (m - 2, b) := by
  have ha0 : m - 1 ≠ 0 := by omega
  have ha1 : m - 1 ≠ 1 := by omega
  have ha2 : m - 1 ≠ 2 := by omega
  have hale : ¬ m - 1 ≤ m / 2 - 1 := by omega
  have hae : ¬ m - 1 = m / 2 := by omega
  have hak : ¬ m - 1 = m / 2 + 1 := by omega
  have ham : ¬ m - 1 ≤ m - 2 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_right hae, ite_eq_right hak, ite_eq_right ham, ite_eq_left hbk]

theorem evenPre_last_hi (m b : Nat) (hm12 : 12 ≤ m) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbk : ¬ b ≤ m / 2) :
    evenPre m (m - 1) b = (1, m - b) := by
  have ha0 : m - 1 ≠ 0 := by omega
  have ha1 : m - 1 ≠ 1 := by omega
  have ha2 : m - 1 ≠ 2 := by omega
  have hale : ¬ m - 1 ≤ m / 2 - 1 := by omega
  have hae : ¬ m - 1 = m / 2 := by omega
  have hak : ¬ m - 1 = m / 2 + 1 := by omega
  have ham : ¬ m - 1 ≤ m - 2 := by omega
  unfold evenPre
  rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_right hb1,
    ite_eq_right hale, ite_eq_right hae, ite_eq_right hak, ite_eq_right ham, ite_eq_right hbk]

/-- The explicit preimage is a left inverse of the even return map. -/
theorem evenPre_evenNext (m y z : Nat) (hm12 : 12 ≤ m) (_heven : m % 2 = 0)
    (hy : y < m) (hz : z < m) :
    evenPre m (evenNext m y z).1 (evenNext m y z).2 = (y, z) := by
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hz0 : z = 0
    · subst hz0
      rw [evenNext_row0_zero]; simp [evenPre_01]
    · rw [evenNext_row0 m z hz0]; simp
      by_cases hz1 : z = 1
      · subst hz1; rw [evenPre_10]
      · by_cases hz2 : z = 2
        · subst hz2; rw [evenPre_20]
        · have ha0 : z ≠ 0 := hz0
          have ha1 : z ≠ 1 := hz1
          have ha2 : z ≠ 2 := hz2
          rw [evenPre_b0 m z ha0 ha1 ha2]
  · by_cases hz0 : z = 0
    · subst hz0
      by_cases hyk : y < m / 2 + 1
      · rw [evenNext_col0_low m y hy0 hyk]; simp
        by_cases hy1 : y = 1
        · subst hy1; rw [evenPre_11]
        · have hb0 : y ≠ 0 := hy0
          have hb1 : y ≠ 1 := hy1
          rw [evenPre_1_low m y hb0 hb1 hyk]
      · by_cases hylast : y + 1 < m
        · rw [evenNext_col0_high m y hy0 hyk hylast]; simp
          have hb0 : y + 1 ≠ 0 := by omega
          have hb1 : y + 1 ≠ 1 := by omega
          have hbk : ¬ y + 1 ≤ m / 2 + 1 := by omega
          rw [evenPre_0_high m (y + 1) hb0 hb1 hbk]
          simp
        · have hyend : y = m - 1 := by omega
          subst hyend
          rw [evenNext_col0_last m hm12]; simp [evenPre_00]
    · by_cases hz1 : z = 1
      · subst hz1
        by_cases hy1 : y = 1
        · subst hy1
          rw [evenNext_one_one m hm12]; simp
          have hb0 : m - 1 ≠ 0 := by omega
          have hb1 : m - 1 ≠ 1 := by omega
          have hbk : ¬ m - 1 ≤ m / 2 := by omega
          rw [evenPre_last_hi m (m - 1) hm12 hb0 hb1 hbk]
          simp; omega
        · have hy2 : 2 ≤ y := by omega
          by_cases hylast : y + 1 < m
          · rw [evenNext_col1 m y hm12 hy2 hylast]; simp
            have ha0 : y + 1 ≠ 0 := by omega
            have ha1 : y + 1 ≠ 1 := by omega
            have ha2 : y + 1 ≠ 2 := by omega
            rw [evenPre_b1 m (y + 1) ha0 ha1 ha2]
            simp
          · have hyend : y = m - 1 := by omega
            subst hyend
            rw [evenNext_col1_last m hm12]; simp
            have hb0 : ¬ (2 : Nat) = 0 := by omega
            have hb1 : ¬ (2 : Nat) = 1 := by omega
            have hbk : 2 ≤ m / 2 + 1 := by omega
            rw [evenPre_0_low m 2 hb0 hb1 hbk]
      · by_cases hyk : m / 2 + 1 ≤ y
        · by_cases hzk : z < m / 2 + 1
          · have hzle : 1 ≤ z := by omega
            by_cases hylast : y + 1 < m
            · rw [evenNext_high_low m y z hyk hylast hzle hzk hz1]; simp
              have hb0 : z ≠ 0 := hz0
              have hb1 : z ≠ 1 := hz1
              have hbk : z ≤ m / 2 := by omega
              by_cases haend : y + 1 = m - 1
              · have hy' : y = m - 2 := by omega
                subst hy'
                have hrow : m - 2 + 1 = m - 1 := by omega
                simp [hrow]
                rw [evenPre_last_lo m z hm12 hb0 hb1 hbk]
              · have ham : y + 1 ≤ m - 2 := by omega
                have ha0 : y + 1 ≠ 0 := by omega
                have ha1 : y + 1 ≠ 1 := by omega
                have ha2 : y + 1 ≠ 2 := by omega
                have hale : ¬ y + 1 ≤ m / 2 - 1 := by omega
                have hae : ¬ y + 1 = m / 2 := by omega
                have hak : ¬ y + 1 = m / 2 + 1 := by omega
                rw [evenPre_hi_lo m (y + 1) z hm12 ha0 ha1 ha2 hb0 hb1 hale hae hak ham hbk]
                simp
            · have hyend : y = m - 1 := by omega
              subst hyend
              rw [evenNext_last_row_low m z hm12 hzle hzk hz1]; simp
              have hb0 : z + 1 ≠ 0 := by omega
              have hb1 : z + 1 ≠ 1 := by omega
              have hbk : z + 1 ≤ m / 2 + 1 := by omega
              rw [evenPre_0_low m (z + 1) hb0 hb1 hbk]
              simp
          · have hzk' : m / 2 + 1 ≤ z := by omega
            rw [evenNext_high_high m y z hm12 hyk hzk' hz1]; simp
            by_cases hzlast : z = m - 1
            · subst hzlast
              have hrow : m - (m - 1) = 1 := by omega
              simp [hrow]
              have hb0 : y ≠ 0 := hy0
              have hb1 : y ≠ 1 := by omega
              have hbk : ¬ y < m / 2 + 1 := by omega
              rw [evenPre_1_high m y hb0 hb1 hbk]
            · by_cases hz2 : z = m - 2
              · subst hz2
                have hrow : m - (m - 2) = 2 := by omega
                simp [hrow]
                have hb0 : y ≠ 0 := hy0
                have hb1 : y ≠ 1 := by omega
                have hbk : ¬ y < m / 2 + 1 := by omega
                rw [evenPre_2_high m y hb0 hb1 hbk]
              · have hale : m - z ≤ m / 2 - 1 := by omega
                have hbhi : ¬ y ≤ m / 2 := by omega
                have ha0 : m - z ≠ 0 := by omega
                have ha1 : m - z ≠ 1 := by omega
                have ha2 : m - z ≠ 2 := by omega
                have hb0 : y ≠ 0 := hy0
                have hb1 : y ≠ 1 := by omega
                rw [evenPre_row_lo_col_hi m (m - z) y ha0 ha1 ha2 hb0 hb1 hale hbhi]
                simp; omega
        · have hylow : y < m / 2 + 1 := by omega
          by_cases hzlast : z = m - 1
          · subst hzlast
            have hy1le : 1 ≤ y := by omega
            rw [evenNext_lastcol m y hm12 hy1le hylow]; simp
            by_cases hy1 : y = 1
            · subst hy1; rw [evenPre_21]
            · have hb0 : y ≠ 0 := hy0
              have hb1 : y ≠ 1 := hy1
              rw [evenPre_2_low m y hb0 hb1 hylow]
          · by_cases hy1 : y = 1
            · subst hy1
              by_cases hzhi : m / 2 ≤ z
              · have hzlt : z + 1 < m := by omega
                rw [evenNext_y1_hi m z hm12 hzhi hzlt hz1]; simp
                have hb0 : z + 1 ≠ 0 := by omega
                have hb1 : z + 1 ≠ 1 := by omega
                have hbk : ¬ z + 1 ≤ m / 2 := by omega
                rw [evenPre_half_hi m (z + 1) hm12 hb0 hb1 hbk]
                simp
              · have hz2 : 2 ≤ z := by omega
                have hzlo : z ≤ m / 2 - 1 := by omega
                rw [evenNext_y1_low m z hm12 hz2 hzlo]; simp
                have hb0 : m - z ≠ 0 := by omega
                have hb1 : m - z ≠ 1 := by omega
                have hbk : ¬ m - z ≤ m / 2 := by omega
                rw [evenPre_last_hi m (m - z) hm12 hb0 hb1 hbk]
                simp; omega
            · have hy2 : 2 ≤ y := by omega
              by_cases hzk1 : z = m / 2
              · subst hzk1
                rw [evenNext_mid_k m y hm12 hy2 hylow]; simp
                have hb0 : y ≠ 0 := hy0
                have hb1 : y ≠ 1 := hy1
                have hbk : y ≤ m / 2 := by omega
                rw [evenPre_k_lo m y hm12 hb0 hb1 hbk]
              · by_cases hzk : m / 2 + 1 ≤ z
                · rw [evenNext_mid_hi m y z hm12 hy2 hylow hzk hz1]; simp
                  have hb0 : y ≠ 0 := hy0
                  have hb1 : y ≠ 1 := hy1
                  have hbk : y ≤ m / 2 := by omega
                  by_cases hale : m - z + 1 ≤ m / 2 - 1
                  · have ha0 : m - z + 1 ≠ 0 := by omega
                    have ha1 : m - z + 1 ≠ 1 := by omega
                    have ha2 : m - z + 1 ≠ 2 := by omega
                    rw [evenPre_row_lo_col_lo m (m - z + 1) y ha0 ha1 ha2 hb0 hb1 hale hbk]
                    simp; omega
                  · have haend : m - z + 1 = m / 2 := by omega
                    rw [haend]
                    rw [evenPre_half_lo m y hm12 hb0 hb1 hbk]
                    simp; omega
                · have hz2 : 2 ≤ z := by omega
                  have hzlo : z ≤ m / 2 - 1 := by omega
                  by_cases hyz : y ≤ z
                  · rw [evenNext_mid_low_le m y z hm12 hy2 hylow hz2 hzlo hyz]; simp
                    have hb0 : m - z ≠ 0 := by omega
                    have hb1 : m - z ≠ 1 := by omega
                    have hbk : ¬ m - z ≤ m / 2 := by omega
                    by_cases hak : m - y = m / 2 + 1
                    · have hy' : y = m / 2 - 1 := by omega
                      have hz' : z = m / 2 - 1 := by omega
                      subst hy'; subst hz'
                      have hcol : m - (m / 2 - 1) = m / 2 + 1 := by omega
                      simp [hcol]
                      have hb0' : m / 2 + 1 ≠ 0 := by omega
                      have hb1' : m / 2 + 1 ≠ 1 := by omega
                      have hbk' : ¬ m / 2 + 1 ≤ m / 2 := by omega
                      have hba : m / 2 + 1 ≤ m / 2 + 1 := by omega
                      rw [evenPre_k_mid m (m / 2 + 1) hm12 hb0' hb1' hbk' hba]
                      simp; omega
                    · have ha0 : m - y ≠ 0 := by omega
                      have ha1 : m - y ≠ 1 := by omega
                      have ha2 : m - y ≠ 2 := by omega
                      have hale : ¬ m - y ≤ m / 2 - 1 := by omega
                      have hae : ¬ m - y = m / 2 := by omega
                      have ham : m - y ≤ m - 2 := by omega
                      have hba : m - z ≤ m - y := by omega
                      rw [evenPre_hi_mid m (m - y) (m - z) ha0 ha1 ha2 hb0 hb1 hale hae hak ham hbk hba]
                      simp; omega
                  · rw [evenNext_mid_low_gt m y z hm12 hy2 hylow hz2 hzlo hyz]; simp
                    have hb0 : m - z + 1 ≠ 0 := by omega
                    have hb1 : m - z + 1 ≠ 1 := by omega
                    have hbk : ¬ m - z + 1 ≤ m / 2 := by omega
                    by_cases hak : m - y + 1 = m / 2 + 1
                    · have hy' : y = m / 2 := by omega
                      subst hy'
                      have hrow : m - m / 2 + 1 = m / 2 + 1 := by omega
                      simp [hrow]
                      have hba : ¬ m - z + 1 ≤ m / 2 + 1 := by omega
                      rw [evenPre_k_hi m (m - z + 1) hm12 hb0 hb1 hbk hba]
                      simp; omega
                    · have ha0 : m - y + 1 ≠ 0 := by omega
                      have ha1 : m - y + 1 ≠ 1 := by omega
                      have ha2 : m - y + 1 ≠ 2 := by omega
                      have hale : ¬ m - y + 1 ≤ m / 2 - 1 := by omega
                      have hae : ¬ m - y + 1 = m / 2 := by omega
                      have ham : m - y + 1 ≤ m - 2 := by omega
                      have hba : ¬ m - z + 1 ≤ m - y + 1 := by omega
                      rw [evenPre_hi_hi m (m - y + 1) (m - z + 1) ha0 ha1 ha2 hb0 hb1 hale hae hak ham hbk hba]
                      simp; omega

theorem evenNext_injective (m y1 z1 y2 z2 : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (hy1 : y1 < m) (hz1 : z1 < m) (hy2 : y2 < m) (hz2 : z2 < m)
    (h : evenNext m y1 z1 = evenNext m y2 z2) :
    y1 = y2 ∧ z1 = z2 := by
  have h1 := evenPre_evenNext m y1 z1 hm12 heven hy1 hz1
  have h2 := evenPre_evenNext m y2 z2 hm12 heven hy2 hz2
  have : (y1, z1) = (y2, z2) := by rw [← h1, ← h2, h]
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end KnuthEx225
