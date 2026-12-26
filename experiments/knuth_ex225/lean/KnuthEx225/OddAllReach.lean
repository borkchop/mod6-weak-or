/-
  Every odd section point reaches `y = 0`.
-/
import KnuthEx225.OddHighReach

namespace KnuthEx225

theorem odd_reaches_of_next (m y z n : Nat)
    (h : (oddIter m n (oddNext m y z)).1 = 0) :
    (oddIter m (n + 1) (y, z)).1 = 0 := by
  simpa [oddIter] using h

theorem odd_high_reaches (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) (hz1 : z ≠ 1) (hzm : z < m) :
    ∃ n, (oddIter m n (y, z)).1 = 0 := by
  have hym : y < m := by omega
  by_cases hz0 : z = 0
  · subst hz0
    exact odd_reaches_high_col0 m y hm11 hyk hym
  · by_cases hzlow : z < m / 2 + 1
    · have hz2 : 2 ≤ z := by omega
      exact odd_reaches_high_low m y z hm11 hyk hym hz2 hzlow
    · have hzk : m / 2 + 1 ≤ z := by omega
      rcases odd_high_lands m y z hm11 hodd hyk hylast hzk hzm with ⟨n, col, hc1, hc2, hn⟩
      have hcol : col < m / 2 + 1 := by omega
      rcases odd_reaches_high_low m (m / 2 + 1) col hm11 (by omega) (by omega) hc1 hcol with ⟨n2, hn2⟩
      refine ⟨n + n2, ?_⟩
      rw [oddIter_add, hn]
      exact hn2

theorem odd_mid_low_reaches (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    ∃ n, (oddIter m n (y, z)).1 = 0 := by
  have hnext := oddNext_mid_low m y z hm11 hy2 (by omega) hz2 hzlo
  by_cases hyz : y ≤ z
  · have hn : oddNext m y z = (m - y, m - z) := by simpa [hyz] using hnext
    have hyk : m / 2 + 1 ≤ m - y := by omega
    have hylast : m - y + 1 < m := by omega
    have hz1 : m - z ≠ 1 := by omega
    have hzm : m - z < m := by omega
    rcases odd_high_reaches m (m - y) (m - z) hm11 hodd hyk hylast hz1 hzm with ⟨n, hhit⟩
    refine ⟨n + 1, ?_⟩
    have := odd_reaches_of_next m y z n (by simpa [hn] using hhit)
    simpa [Nat.add_comm] using this
  · have hn : oddNext m y z = (m - y + 1, m - z + 1) := by simpa [hyz] using hnext
    have hyk : m / 2 + 1 ≤ m - y + 1 := by omega
    have hylast : m - y + 1 + 1 < m := by omega
    have hz1 : m - z + 1 ≠ 1 := by omega
    have hzm : m - z + 1 < m := by omega
    rcases odd_high_reaches m (m - y + 1) (m - z + 1) hm11 hodd hyk hylast hz1 hzm with ⟨n, hhit⟩
    refine ⟨n + 1, ?_⟩
    have := odd_reaches_of_next m y z n (by simpa [hn] using hhit)
    simpa [Nat.add_comm] using this

theorem odd_mid_k_reaches (m y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    ∃ n, (oddIter m n (y, m / 2 + 1)).1 = 0 := by
  have hn := oddNext_mid_k m y hm11 hy2 hyh
  rcases odd_high_reaches m (m / 2 + 1) y hm11 hodd (by omega) (by omega) (by omega) (by omega) with ⟨n, hhit⟩
  refine ⟨n + 1, ?_⟩
  have := odd_reaches_of_next m y (m / 2 + 1) n (by simpa [hn] using hhit)
  simpa [Nat.add_comm] using this

theorem odd_mid_half_reaches (m y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    ∃ n, (oddIter m n (y, m / 2)).1 = 0 := by
  have hn := oddNext_mid_half m y hm11 hy2 hyh
  have hyk : m / 2 + 1 ≤ m - y := by omega
  have hylast : m - y + 1 < m := by omega
  rcases odd_high_reaches m (m - y) (m / 2 + 1) hm11 hodd hyk hylast (by omega) (by omega) with ⟨n, hhit⟩
  refine ⟨n + 1, ?_⟩
  have := odd_reaches_of_next m y (m / 2) n (by simpa [hn] using hhit)
  simpa [Nat.add_comm] using this

theorem odd_mid_hi_reaches (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hyhalf : y ≤ m / 2 - 1) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    ∃ n, (oddIter m n (y, z)).1 = 0 := by
  have hn := oddNext_mid_hi m y z hm11 hy2 hyhalf hzk hzlast
  have hrow2 : 2 ≤ m - z + 1 := by omega
  have hrowh : m - z + 1 ≤ m / 2 := by omega
  have hcol2 : 2 ≤ y + 1 := by omega
  by_cases hcol : y + 1 ≤ m / 2 - 1
  · rcases odd_mid_low_reaches m (m - z + 1) (y + 1) hm11 hodd hrow2 hrowh hcol2 hcol with ⟨n, hhit⟩
    refine ⟨n + 1, ?_⟩
    have := odd_reaches_of_next m y z n (by simpa [hn] using hhit)
    simpa [Nat.add_comm] using this
  · have hhalf : y + 1 = m / 2 := by omega
    rcases odd_mid_half_reaches m (m - z + 1) hm11 hodd hrow2 hrowh with ⟨n, hhit⟩
    refine ⟨n + 1, ?_⟩
    have := odd_reaches_of_next m y z n (by simpa [hn, hhalf] using hhit)
    simpa [Nat.add_comm] using this

theorem odd_half_hi_reaches (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    ∃ n, (oddIter m n (m / 2, z)).1 = 0 := by
  have hn := oddNext_half_hi m z hm11 hzk hzlast
  have hy2 : 2 ≤ m - z := by omega
  have hyh : m - z ≤ m / 2 := by omega
  rcases odd_mid_k_reaches m (m - z) hm11 hodd hy2 hyh with ⟨n, hhit⟩
  refine ⟨n + 1, ?_⟩
  have := odd_reaches_of_next m (m / 2) z n (by simpa [hn] using hhit)
  simpa [Nat.add_comm] using this

theorem odd_lastcol_low_reaches (m y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hyhalf : y ≤ m / 2 - 1) :
    ∃ n, (oddIter m n (y, m - 1)).1 = 0 := by
  have hn := oddNext_lastcol_low m y hm11 (by omega) hyhalf
  have hcol2 : 2 ≤ y + 1 := by omega
  by_cases hcol : y + 1 ≤ m / 2 - 1
  · rcases odd_mid_low_reaches m 2 (y + 1) hm11 hodd (by omega) (by omega) hcol2 hcol with ⟨n, hhit⟩
    refine ⟨n + 1, ?_⟩
    have := odd_reaches_of_next m y (m - 1) n (by simpa [hn] using hhit)
    simpa [Nat.add_comm] using this
  · have hhalf : y + 1 = m / 2 := by omega
    rcases odd_mid_half_reaches m 2 hm11 hodd (by omega) (by omega) with ⟨n, hhit⟩
    refine ⟨n + 1, ?_⟩
    have := odd_reaches_of_next m y (m - 1) n (by simpa [hn, hhalf] using hhit)
    simpa [Nat.add_comm] using this

theorem odd_y1_hi_reaches (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hzlo : m / 2 ≤ z) (hzhi : z ≤ m / 2 + 1) :
    ∃ n, (oddIter m n (1, z)).1 = 0 := by
  have hn := oddNext_y1_hi m z hm11 hzlo hzhi
  rcases odd_high_reaches m (m / 2 + 1) (z + 2) hm11 hodd (by omega) (by omega) (by omega) (by omega) with ⟨n, hhit⟩
  refine ⟨n + 1, ?_⟩
  have := odd_reaches_of_next m 1 z n (by simpa [hn] using hhit)
  simpa [Nat.add_comm] using this

theorem odd_y1_rest_reaches (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    ∃ n, (oddIter m n (1, z)).1 = 0 := by
  have hn := oddNext_y1_rest m z hm11 hzk hzlast
  have hrow2 : 2 ≤ m - z + 1 := by omega
  have hrowh : m - z + 1 ≤ m / 2 := by omega
  rcases odd_mid_low_reaches m (m - z + 1) 2 hm11 hodd hrow2 hrowh (by omega) (by omega) with ⟨n, hhit⟩
  refine ⟨n + 1, ?_⟩
  have := odd_reaches_of_next m 1 z n (by simpa [hn] using hhit)
  simpa [Nat.add_comm] using this

theorem odd_y1_last_reaches (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    ∃ n, (oddIter m n (1, m - 1)).1 = 0 := by
  have hn := oddNext_y1_last m hm11
  rcases odd_mid_low_reaches m 2 2 hm11 hodd (by omega) (by omega) (by omega) (by omega) with ⟨n, hhit⟩
  refine ⟨n + 1, ?_⟩
  have := odd_reaches_of_next m 1 (m - 1) n (by simpa [hn] using hhit)
  simpa [Nat.add_comm] using this

theorem odd_lastcol_half_reaches (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    ∃ n, (oddIter m n (m / 2, m - 1)).1 = 0 := by
  have hn := oddNext_lastcol_half m hm11
  rcases odd_y1_hi_reaches m (m / 2 + 1) hm11 hodd (by omega) (by omega) with ⟨n, hhit⟩
  refine ⟨n + 1, ?_⟩
  have := odd_reaches_of_next m (m / 2) (m - 1) n (by simpa [hn] using hhit)
  simpa [Nat.add_comm] using this

theorem odd_last_k_reaches (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    ∃ n, (oddIter m n (m - 1, m / 2 + 1)).1 = 0 := by
  have hn := oddNext_last_k m hm11
  rcases odd_lastcol_half_reaches m hm11 hodd with ⟨n, hhit⟩
  refine ⟨n + 1, ?_⟩
  have := odd_reaches_of_next m (m - 1) (m / 2 + 1) n (by simpa [hn] using hhit)
  simpa [Nat.add_comm] using this

theorem oddIter_col1_climb (m y : Nat) (hm11 : 11 ≤ m)
    (hy2 : 2 ≤ y) (hyk : y ≤ m / 2 + 2) :
    oddIter m (m / 2 + 2 - y) (y, 1) = (m / 2 + 2, 1) := by
  have hmain : ∀ t y, m / 2 + 2 - y = t → 2 ≤ y → y ≤ m / 2 + 2 →
      oddIter m t (y, 1) = (m / 2 + 2, 1) := by
    intro t
    induction t with
    | zero =>
      intro y ht hy2 hyk
      have : y = m / 2 + 2 := by omega
      simp [oddIter, this]
    | succ t ih =>
      intro y ht hy2 hyk
      have hyk' : y ≤ m / 2 + 1 := by omega
      have hnext := oddNext_col1_low m y hm11 hy2 hyk'
      have hyadd : y + (t + 1) = m / 2 + 2 := by
        have := (Nat.sub_eq_iff_eq_add hyk).1 ht
        omega
      have hsum : m / 2 + 2 = t + (y + 1) := by omega
      have ht' : m / 2 + 2 - (y + 1) = t :=
        Nat.sub_eq_of_eq_add hsum
      have hrec := ih (y + 1) ht' (by omega) (by omega)
      rw [oddIter_succ, hnext]
      exact hrec
  exact hmain _ y rfl hy2 hyk

theorem odd_col1_reaches_before_last (m y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hylast : y + 1 < m) :
    ∃ n, (oddIter m n (y, 1)).1 = 0 := by
  by_cases hlow : y ≤ m / 2 + 1
  · have hclimb := oddIter_col1_climb m y hm11 hy2 (by omega)
    have hnext := oddNext_col1_mid m (m / 2 + 2) hm11 (by omega) (by omega)
    rcases odd_high_reaches m (m / 2 + 1) (m / 2 + 4) hm11 hodd (by omega) (by omega) (by omega) (by omega) with ⟨n, hhit⟩
    refine ⟨((m / 2 + 2 - y) + 1) + n, ?_⟩
    have hstep : oddIter m ((m / 2 + 2 - y) + 1) (y, 1) = (m / 2 + 1, m / 2 + 4) := by
      rw [oddIter_apply_succ, hclimb, hnext]
    rw [oddIter_add, hstep]
    exact hhit
  · by_cases hmid : y + 2 < m
    · have hnext := oddNext_col1_mid m y hm11 (by omega) hmid
      rcases odd_high_reaches m (m / 2 + 1) (y + 2) hm11 hodd (by omega) (by omega) (by omega) (by omega) with ⟨n, hhit⟩
      refine ⟨n + 1, ?_⟩
      have := odd_reaches_of_next m y 1 n (by simpa [hnext] using hhit)
      simpa [Nat.add_comm] using this
    · have hy : y = m - 2 := by omega
      subst hy
      have hnext := oddNext_col1_penult m hm11
      rcases odd_last_k_reaches m hm11 hodd with ⟨n, hhit⟩
      refine ⟨n + 1, ?_⟩
      have := odd_reaches_of_next m (m - 2) 1 n (by simpa [hnext] using hhit)
      simpa [Nat.add_comm] using this

theorem odd_col1_reaches (m y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hym : y < m) :
    ∃ n, (oddIter m n (y, 1)).1 = 0 := by
  by_cases hlast : y = m - 1
  · subst hlast
    have hnext := oddNext_col1_last m hm11
    rcases odd_col1_reaches_before_last m 2 hm11 hodd (by omega) (by omega) with ⟨n, hhit⟩
    refine ⟨n + 1, ?_⟩
    have := odd_reaches_of_next m (m - 1) 1 n (by simpa [hnext] using hhit)
    simpa [Nat.add_comm] using this
  · exact odd_col1_reaches_before_last m y hm11 hodd hy2 (by omega)

theorem odd_last_high_reaches (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    ∃ n, (oddIter m n (m - 1, z)).1 = 0 := by
  have hn := oddNext_last_high m z hm11 hzk hzlast
  rcases odd_col1_reaches m (z + 1) hm11 hodd (by omega) (by omega) with ⟨n, hhit⟩
  refine ⟨n + 1, ?_⟩
  have := odd_reaches_of_next m (m - 1) z n (by simpa [hn] using hhit)
  simpa [Nat.add_comm] using this

theorem odd_y1_low_reaches (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    ∃ n, (oddIter m n (1, z)).1 = 0 := by
  have hn := oddNext_y1_low m z hm11 hz2 hzlo
  by_cases hcolk : m - z = m / 2 + 1
  · rcases odd_last_k_reaches m hm11 hodd with ⟨n, hhit⟩
    refine ⟨n + 1, ?_⟩
    have := odd_reaches_of_next m 1 z n (by simpa [hn, hcolk] using hhit)
    simpa [Nat.add_comm] using this
  · have hcol : m / 2 + 2 ≤ m - z := by omega
    have hlast : m - z + 1 < m := by omega
    rcases odd_last_high_reaches m (m - z) hm11 hodd hcol hlast with ⟨n, hhit⟩
    refine ⟨n + 1, ?_⟩
    have := odd_reaches_of_next m 1 z n (by simpa [hn] using hhit)
    simpa [Nat.add_comm] using this

theorem odd_col0_low_reaches (m y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) :
    ∃ n, (oddIter m n (y, 0)).1 = 0 := by
  have hn := oddNext_col0_low m y (by omega) hyk
  by_cases hy1 : y = 1
  · omega
  · by_cases hlo : y ≤ m / 2 - 1
    · rcases odd_y1_low_reaches m y hm11 hodd hy2 hlo with ⟨n, hhit⟩
      refine ⟨n + 1, ?_⟩
      have := odd_reaches_of_next m y 0 n (by simpa [hn] using hhit)
      simpa [Nat.add_comm] using this
    · have hhi : m / 2 ≤ y := by omega
      rcases odd_y1_hi_reaches m y hm11 hodd hhi (by omega) with ⟨n, hhit⟩
      refine ⟨n + 1, ?_⟩
      have := odd_reaches_of_next m y 0 n (by simpa [hn] using hhit)
      simpa [Nat.add_comm] using this

theorem odd_one_zero_reaches (m : Nat) (hm11 : 11 ≤ m) :
    ∃ n, (oddIter m n (1, 0)).1 = 0 := by
  refine ⟨3, ?_⟩
  have h1 : oddNext m 1 0 = (1, 1) := oddNext_col0_low m 1 (by omega) (by omega)
  have h2 : oddNext m 1 1 = (m - 1, m - 1) := oddNext_one_one m hm11
  have h3 : oddNext m (m - 1) (m - 1) = (0, 2) := oddNext_last_last m hm11
  simp [oddIter, h1, h2, h3]

theorem odd_one_one_reaches (m : Nat) (hm11 : 11 ≤ m) :
    ∃ n, (oddIter m n (1, 1)).1 = 0 := by
  refine ⟨2, ?_⟩
  have h2 : oddNext m 1 1 = (m - 1, m - 1) := oddNext_one_one m hm11
  have h3 : oddNext m (m - 1) (m - 1) = (0, 2) := oddNext_last_last m hm11
  simp [oddIter, h2, h3]

theorem reaches_y0_odd (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy : y < m) (hz : z < m) :
    ∃ n, (oddIter m n (y, z)).1 = 0 := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [oddIter, hy0]⟩
  · by_cases hz1 : z = 1
    · subst hz1
      by_cases hy1 : y = 1
      · subst hy1
        exact odd_one_one_reaches m hm11
      · exact odd_col1_reaches m y hm11 hodd (by omega) hy
    · by_cases hyhigh : m / 2 + 1 ≤ y
      · by_cases hylast : y + 1 < m
        · exact odd_high_reaches m y z hm11 hodd hyhigh hylast hz1 hz
        · have hyend : y = m - 1 := by omega
          subst hyend
          by_cases hz0 : z = 0
          · subst hz0
            exact odd_reaches_high_col0 m (m - 1) hm11 (by omega) (by omega)
          · by_cases hzlow : z < m / 2 + 1
            · exact odd_reaches_high_low m (m - 1) z hm11 (by omega) (by omega) (by omega) hzlow
            · by_cases hzk : z = m / 2 + 1
              · subst hzk
                exact odd_last_k_reaches m hm11 hodd
              · by_cases hzlast : z + 1 < m
                · exact odd_last_high_reaches m z hm11 hodd (by omega) hzlast
                · have : z = m - 1 := by omega
                  subst this
                  refine ⟨1, ?_⟩
                  simp [oddIter_one, oddNext_last_last m hm11]
      · -- rows 1 through h
        by_cases hz0 : z = 0
        · subst hz0
          by_cases hy1 : y = 1
          · subst hy1
            exact odd_one_zero_reaches m hm11
          · exact odd_col0_low_reaches m y hm11 hodd (by omega) (by omega)
        · by_cases hy1 : y = 1
          · subst hy1
            by_cases hlo : z ≤ m / 2 - 1
            · exact odd_y1_low_reaches m z hm11 hodd (by omega) hlo
            · by_cases hhi : z ≤ m / 2 + 1
              · exact odd_y1_hi_reaches m z hm11 hodd (by omega) hhi
              · by_cases hzlast : z + 1 < m
                · exact odd_y1_rest_reaches m z hm11 hodd (by omega) hzlast
                · have : z = m - 1 := by omega
                  subst this
                  exact odd_y1_last_reaches m hm11 hodd
          · by_cases hzlow : z ≤ m / 2 - 1
            · exact odd_mid_low_reaches m y z hm11 hodd (by omega) (by omega) (by omega) hzlow
            · by_cases hzhalf : z = m / 2
              · subst hzhalf
                exact odd_mid_half_reaches m y hm11 hodd (by omega) (by omega)
              · by_cases hzk : z = m / 2 + 1
                · subst hzk
                  exact odd_mid_k_reaches m y hm11 hodd (by omega) (by omega)
                · by_cases hzlast : z = m - 1
                  · subst hzlast
                    by_cases hyhalf : y = m / 2
                    · subst hyhalf
                      exact odd_lastcol_half_reaches m hm11 hodd
                    · exact odd_lastcol_low_reaches m y hm11 hodd (by omega) (by omega)
                  · by_cases hyhalf : y = m / 2
                    · subst hyhalf
                      exact odd_half_hi_reaches m z hm11 hodd (by omega) (by omega)
                    · exact odd_mid_hi_reaches m y z hm11 hodd (by omega) (by omega) (by omega) (by omega)

end KnuthEx225
