/-
  Odd section cycle and the Hamiltonian theorem for odd moduli.
-/
import KnuthEx225.OddPreRecover
import KnuthEx225.Induced
import KnuthEx225.Cycle

namespace KnuthEx225

def pairCodeOdd (m : Nat) (p : Nat × Nat) : Nat := p.1 * m + p.2

theorem pairCodeOdd_lt (m y z : Nat) (hm : 0 < m) (hy : y < m) (hz : z < m) :
    pairCodeOdd m (y, z) < m * m := by
  have h1 : y * m + z < y * m + m := Nat.add_lt_add_left hz _
  have h2 : y * m + m = (y + 1) * m := by
    rw [Nat.succ_mul]
  have h3 : (y + 1) * m ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hy)
  have h4 : y * m + z < m * m := by
    have : y * m + z < (y + 1) * m := by
      rw [← h2]
      exact h1
    exact Nat.lt_of_lt_of_le this h3
  simpa [pairCodeOdd] using h4

theorem pairCodeOdd_inj (m y1 z1 y2 z2 : Nat) (hm : 0 < m) (hz1 : z1 < m) (hz2 : z2 < m)
    (h : pairCodeOdd m (y1, z1) = pairCodeOdd m (y2, z2)) :
    y1 = y2 ∧ z1 = z2 := by
  have hz1' : (y1 * m + z1) % m = z1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz1]
  have hz2' : (y2 * m + z2) % m = z2 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz2]
  have hy1' : (y1 * m + z1) / m = y1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hz1, Nat.add_zero]
  have hy2' : (y2 * m + z2) / m = y2 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hz2, Nat.add_zero]
  have hz : z1 = z2 := by
    have := congrArg (fun t => t % m) h
    simpa [pairCodeOdd, hz1', hz2'] using this
  have hy : y1 = y2 := by
    have := congrArg (fun t => t / m) h
    simpa [pairCodeOdd, hy1', hy2'] using this
  exact ⟨hy, hz⟩

theorem nodup_of_lt_length_odd (l : List Nat) (N : Nat)
    (hlt : ∀ x, x ∈ l → x < N) (hnd : l.Nodup) : l.length ≤ N := by
  have hsub : ∀ x, x ∈ l → x ∈ List.range N := by
    intro x hx
    exact mem_range_of_lt (hlt x hx)
  have := nodup_subset_length l (List.range N) hnd hsub
  simpa [List.length_range] using this

theorem exists_dup_range_map_odd (n : Nat) (f : Nat → Nat)
    (hnd : ¬ ((List.range n).map f).Nodup) :
    ∃ i j, i < n ∧ j < n ∧ i < j ∧ f i = f j := by
  induction n with
  | zero =>
    simp at hnd
  | succ n ih =>
    have hmap : (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by
      simp [List.range_succ]
    rw [hmap] at hnd
    by_cases hpref : ((List.range n).map f).Nodup
    · have hmem : f n ∈ (List.range n).map f := by
        by_cases hin : f n ∈ (List.range n).map f
        · exact hin
        · refine False.elim (hnd ?_)
          rw [List.nodup_append]
          refine ⟨hpref, by simp, ?_⟩
          intro x hx y hy
          simp at hy
          subst hy
          intro heq
          exact hin (heq ▸ hx)
      rcases List.mem_map.mp hmem with ⟨i, hi, hfi⟩
      have hi' : i < n := List.mem_range.mp hi
      exact ⟨i, n, Nat.lt_succ_of_lt hi', Nat.lt_succ_self n, hi', hfi⟩
    · rcases ih hpref with ⟨i, j, hi, hj, hij, hf⟩
      exact ⟨i, j, Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj, hij, hf⟩


set_option maxHeartbeats 800000 in
theorem oddPre_bounds (m a b : Nat) (hm11 : 11 ≤ m) (ha : a < m) (hb : b < m) :
    (oddPre m a b).1 < m ∧ (oddPre m a b).2 < m := by
  have hm2 : ¬ m < 2 := by omega
  have hhalf1 : m / 2 ≠ 1 := by omega
  have hmne2 : m ≠ 2 := by omega
  unfold oddPre
  dsimp
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0; simp [hhalf1, hmne2, hm2]; omega
    · by_cases hb1 : b = 1
      · subst hb1; simp [hhalf1, hmne2, hm2, hb0]; omega
      · by_cases hb2 : b = 2
        · subst hb2; simp [hhalf1, hmne2, hm2, hb0, hb1]; omega
        · by_cases hbk : b ≤ m / 2 + 1
          · simp [hhalf1, hmne2, hm2, hb0, hb1, hb2, hbk]; omega
          · simp [hhalf1, hmne2, hm2, hb0, hb1, hb2, hbk]; omega
  · by_cases hb0 : b = 0
    · subst hb0; simp [hhalf1, hmne2, hm2, ha0]; omega
    · by_cases ha1 : a = 1
      · subst ha1
        by_cases hb1 : b = 1
        · subst hb1; simp [hhalf1, hmne2, hm2, hb0]; omega
        · by_cases hbh : b ≤ m / 2
          · simp [hhalf1, hmne2, hm2, hb0, hb1, hbh]; omega
          · by_cases hbk : b = m / 2 + 1
            · subst hbk; simp [hhalf1, hmne2, hm2, hb0, hb1, hbh]; omega
            · simp [hhalf1, hmne2, hm2, hb0, hb1, hbh, hbk]; omega
      · by_cases hb1 : b = 1
        · subst hb1
          by_cases ha2 : a = 2
          · subst ha2; simp [hhalf1, hmne2, hm2, ha0, ha1, hb0]; omega
          · by_cases hale : a ≤ m / 2 + 2
            · simp [hhalf1, hmne2, hm2, ha0, ha1, hb0, ha2, hale]; omega
            · by_cases hlast : a = m - 1
              · subst hlast; simp [hhalf1, hmne2, hm2, ha0, ha1, hb0, ha2, hale]; omega
              · simp [hhalf1, hmne2, hm2, ha0, ha1, hb0, ha2, hale, hlast]; omega
        · by_cases hpen : a = m - 1 ∧ b = m / 2 + 1
          · rcases hpen with ⟨rfl, rfl⟩
            simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1]; omega
          · by_cases h2h : a = 2 ∧ b ≤ m / 2
            · rcases h2h with ⟨rfl, hbh⟩
              have hne : (2 : Nat) ≠ m - 1 := by omega
              simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, hbh, hne]; omega
            · by_cases h2l : a = 2 ∧ b = m - 1
              · rcases h2l with ⟨rfl, rfl⟩
                have hne : (2 : Nat) ≠ m - 1 := by omega
                have hnh : ¬ m - 1 ≤ m / 2 := by omega
                simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, h2h, hne, hnh]; omega
              · by_cases ha2 : a = 2
                · subst ha2
                  have hne : (2 : Nat) ≠ m - 1 := by omega
                  have hnh : ¬ b ≤ m / 2 := by
                    intro hbh
                    exact h2h ⟨rfl, hbh⟩
                  have hnl : b ≠ m - 1 := by
                    intro hbl
                    exact h2l ⟨rfl, hbl⟩
                  simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, hne, hnh, hnl]; omega
                · by_cases hb2 : b = 2 ∧ a ≤ m / 2
                  · rcases hb2 with ⟨rfl, hah⟩
                    simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hah]; omega
                  · by_cases hk12 : a = m / 2 + 1 ∧ (b = m / 2 + 2 ∨ b = m / 2 + 3)
                    · rcases hk12 with ⟨rfl, hb⟩
                      have hnh : ¬ b ≤ m / 2 := by omega
                      simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hb, hnh]; omega
                    · by_cases hk3 : a = m / 2 + 1 ∧ m / 2 + 4 ≤ b
                      · rcases hk3 with ⟨rfl, hb⟩
                        have hnh : ¬ b ≤ m / 2 := by omega
                        have hne : ¬ (b = m / 2 + 2 ∨ b = m / 2 + 3) := by omega
                        simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hk12, hb, hnh, hne]; omega
                      · by_cases hkh : a = m / 2 + 1 ∧ b ≤ m / 2
                        · rcases hkh with ⟨rfl, hbh⟩
                          have hne : ¬ (b = m / 2 + 2 ∨ b = m / 2 + 3) := by omega
                          have hn3 : ¬ m / 2 + 4 ≤ b := by omega
                          simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hne, hn3, hbh]; omega
                        · by_cases hkk : a = m / 2 + 1 ∧ b = m / 2 + 1
                          · rcases hkk with ⟨rfl, rfl⟩
                            have hnh : ¬ m / 2 + 1 ≤ m / 2 := by omega
                            have hne : ¬ (m / 2 + 1 = m / 2 + 2 ∨ m / 2 + 1 = m / 2 + 3) := by omega
                            have hn3 : ¬ m / 2 + 4 ≤ m / 2 + 1 := by omega
                            have hklast : m / 2 + 1 ≠ m - 1 := by omega
                            simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hnh, hne, hn3, hklast]; omega
                          · by_cases hhk : a = m / 2 ∧ b = m / 2 + 1
                            · rcases hhk with ⟨rfl, rfl⟩
                              have hne : m / 2 ≠ m / 2 + 1 := by omega
                              have hnh : ¬ m / 2 + 1 ≤ m / 2 := by omega
                              have hlast : m / 2 ≠ m - 1 := by omega
                              simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hne, hnh, hlast]; omega
                            · by_cases hhalf : a ≤ m / 2 - 1 ∧ b = m / 2 + 1
                              · rcases hhalf with ⟨hah, rfl⟩
                                have hne : a ≠ m / 2 := by
                                  have : a < m / 2 := Nat.lt_of_le_pred (by omega) hah
                                  omega
                                have hne2 : a ≠ m / 2 + 1 := by omega
                                have hnh : ¬ m / 2 + 1 ≤ m / 2 := by omega
                                have hlast : a ≠ m - 1 := by omega
                                simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hah, hne, hne2, hnh, hlast]; omega
                              · by_cases hlow : m / 2 + 2 ≤ a ∧ b ≤ m / 2
                                · rcases hlow with ⟨hah, hbh⟩
                                  have hnk : a ≠ m / 2 + 1 := by omega
                                  have hnah : ¬ a ≤ m / 2 := by omega
                                  have hnhalf : a ≠ m / 2 := by omega
                                  have hbk : b ≠ m / 2 + 1 := by omega
                                  simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hah, hbh, hnk, hnah, hnhalf, hbk]; omega
                                · by_cases hhl : a = m / 2 ∧ b = m - 1
                                  · rcases hhl with ⟨rfl, rfl⟩
                                    have hnh : ¬ m - 1 ≤ m / 2 := by omega
                                    have hne : m / 2 ≠ m / 2 + 1 := by omega
                                    have hlast : m / 2 ≠ m - 1 := by omega
                                    have hm3 : m ≠ 3 := by omega
                                    have hmk : m ≠ m / 2 + 2 := by omega
                                    simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hnh, hne, hlast, hm3, hmk]; omega
                                  · by_cases hhh : a = m / 2 ∧ m / 2 + 2 ≤ b
                                    · rcases hhh with ⟨rfl, hbh⟩
                                      have hnh : ¬ b ≤ m / 2 := by omega
                                      have hnl : b ≠ m - 1 := by
                                        intro hbl
                                        exact hhl ⟨rfl, hbl⟩
                                      have hne : m / 2 ≠ m / 2 + 1 := by omega
                                      have hbne : b ≠ 2 := by omega
                                      have hlast : m / 2 ≠ m - 1 := by omega
                                      have hbk : b ≠ m / 2 + 1 := by omega
                                      simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hbh, hnh, hnl, hne, hbne, hlast, hbk]; omega
                                    · by_cases hmid : a ≤ m / 2 ∧ b ≤ m / 2
                                      · rcases hmid with ⟨hah, hbh⟩
                                        have hbne : b ≠ 2 := by
                                          intro hb
                                          exact hb2 ⟨hb, hah⟩
                                        have hnk : a ≠ m / 2 + 1 := by omega
                                        have hbk : b ≠ m / 2 + 1 := by omega
                                        have hhalfrow : ¬ (a ≤ m / 2 - 1 ∧ b = m / 2 + 1) := by omega
                                        have hlow' : ¬ m / 2 + 2 ≤ a := by omega
                                        have hnl : b ≠ m - 1 := by omega
                                        have hbhigh : ¬ m / 2 + 2 ≤ b := by omega
                                        simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hah, hbh, hbne, hnk, hbk, hhalfrow, hlow', hnl, hbhigh]; omega
                                      · by_cases hhigh : m / 2 + 1 ≤ a ∧ m / 2 + 1 ≤ b
                                        · rcases hhigh with ⟨hah, hbh⟩
                                          by_cases hba : b ≤ a
                                          · have hnk : a ≠ m / 2 + 1 := by
                                              intro ha
                                              exact hkk ⟨ha, by omega⟩
                                            have hbne : b ≠ 2 := by omega
                                            have hnhalf : a ≠ m / 2 := by omega
                                            have hbh' : ¬ b ≤ m / 2 := by omega
                                            have hnah : ¬ a ≤ m / 2 := by omega
                                            have hhalfrow : ¬ (a ≤ m / 2 - 1 ∧ b = m / 2 + 1) := by omega
                                            simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hah, hbh, hba, hnk, hbne, hnhalf, hbh', hnah, hhalfrow]; omega
                                          · have hnk : a ≠ m / 2 + 1 := by omega
                                            have hbne : b ≠ 2 := by omega
                                            have hnhalf : a ≠ m / 2 := by omega
                                            have hbh' : ¬ b ≤ m / 2 := by omega
                                            have hnah : ¬ a ≤ m / 2 := by omega
                                            have hhalfrow : ¬ (a ≤ m / 2 - 1 ∧ b = m / 2 + 1) := by omega
                                            simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hah, hbh, hba, hnk, hbne, hnhalf, hbh', hnah, hhalfrow]; omega
                                        · by_cases hah : a ≤ m / 2
                                          · have hbh : ¬ b ≤ m / 2 := by
                                              intro hb
                                              exact hmid ⟨hah, hb⟩
                                            have hbk : b ≠ m / 2 + 1 := by
                                              intro hb
                                              by_cases hhalfa : a ≤ m / 2 - 1
                                              · exact hhalf ⟨hhalfa, hb⟩
                                              · have : a = m / 2 := by omega
                                                exact hhk ⟨this, hb⟩
                                            have hbhigh : m / 2 + 2 ≤ b ∨ b = m - 1 ∨ b = m / 2 + 2 := by omega
                                            have hnk : a ≠ m / 2 + 1 := by omega
                                            have hbne2 : b ≠ 2 := by omega
                                            have hnak : ¬ m / 2 + 1 ≤ a := by omega
                                            simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hah, hbh, hbk, hnk, hbne2, hhl, hhh, hnak]
                                            all_goals (constructor <;> omega)
                                          · have hak : m / 2 + 1 ≤ a := by omega
                                            have hbh : b ≤ m / 2 := by
                                              by_cases hb : b ≤ m / 2
                                              · exact hb
                                              · have hbk : m / 2 + 1 ≤ b := by omega
                                                exact False.elim (hhigh ⟨hak, hbk⟩)
                                            have hnk : a ≠ m / 2 + 1 := by
                                              intro ha
                                              exact hkh ⟨ha, hbh⟩
                                            have hlow' : m / 2 + 2 ≤ a := by omega
                                            simp [hhalf1, hmne2, hm2, ha0, hb0, ha1, hb1, hpen, ha2, hb2, hah, hbh, hnk, hlow']
                                            all_goals (constructor <;> omega)

theorem oddNext_injective (m y1 z1 y2 z2 : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy1 : y1 < m) (hz1 : z1 < m) (hy2 : y2 < m) (hz2 : z2 < m)
    (h : oddNext m y1 z1 = oddNext m y2 z2) :
    y1 = y2 ∧ z1 = z2 := by
  have h1 := oddPre_oddNext m y1 z1 hm11 hodd hy1 hz1
  have h2 := oddPre_oddNext m y2 z2 hm11 hodd hy2 hz2
  have : (y1, z1) = (y2, z2) := by
    rw [← h1, ← h2, h]
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem oddIter_injective (m n y1 z1 y2 z2 : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy1 : y1 < m) (hz1 : z1 < m) (hy2 : y2 < m) (hz2 : z2 < m)
    (h : oddIter m n (y1, z1) = oddIter m n (y2, z2)) :
    y1 = y2 ∧ z1 = z2 := by
  induction n generalizing y1 z1 y2 z2 with
  | zero =>
    simp [oddIter] at h
    exact h
  | succ n ih =>
    have hb1 := oddNext_bounds m y1 z1 (by omega) hm11 hy1 hz1
    have hb2 := oddNext_bounds m y2 z2 (by omega) hm11 hy2 hz2
    have h' : oddIter m n (oddNext m y1 z1) = oddIter m n (oddNext m y2 z2) := h
    have hnext := ih (oddNext m y1 z1).1 (oddNext m y1 z1).2
      (oddNext m y2 z2).1 (oddNext m y2 z2).2 hb1.1 hb1.2 hb2.1 hb2.2 h'
    have heq : oddNext m y1 z1 = oddNext m y2 z2 := Prod.ext hnext.1 hnext.2
    exact oddNext_injective m y1 z1 y2 z2 hm11 hodd hy1 hz1 hy2 hz2 heq

theorem oddIter_add_left (m a b : Nat) (p : Nat × Nat) :
    oddIter m (a + b) p = oddIter m a (oddIter m b p) := by
  rw [Nat.add_comm, oddIter_add]

theorem y0_from_origin_index (m i : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) (hi : i < m) :
    ∃ n, oddIter m n (0, 0) = (0, oddCycleAt m i) := by
  induction i with
  | zero =>
    exact ⟨0, by simp [oddIter, oddCycleAt]⟩
  | succ i ih =>
    have hi' : i < m := Nat.lt_of_succ_lt hi
    rcases ih hi' with ⟨n, hn⟩
    rcases y0_induced_odd m (oddCycleAt m i) hm11 hodd (oddCycleAt_lt m i hm11 hi') with
      ⟨k, _, hk⟩
    refine ⟨n + k, ?_⟩
    rw [oddIter_add, hn, hk, oddCycleAt_succ m i hm11 hodd hi']
    have hmod : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt hi
    simp [hmod]

theorem y0_from_origin_odd (m t : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) (ht : t < m) :
    ∃ n, oddIter m n (0, 0) = (0, t) := by
  rcases oddCycleAt_hits m t hm11 ht with ⟨i, hi, hiz⟩
  rcases y0_from_origin_index m i hm11 hodd hi with ⟨n, hn⟩
  exact ⟨n, by simpa [hiz] using hn⟩

theorem origin_period_odd (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    ∃ L, 1 ≤ L ∧ L ≤ m * m ∧ oddIter m L (0, 0) = (0, 0) := by
  let f := fun i => pairCodeOdd m (oddIter m i (0, 0))
  let codes := (List.range (m * m + 1)).map f
  have hlen : codes.length = m * m + 1 := by
    simp [codes, List.length_map, List.length_range]
  have hlt : ∀ x, x ∈ codes → x < m * m := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    have hb := oddIter_bounds m i 0 0 (by omega) hm11 (by omega) (by omega)
    exact pairCodeOdd_lt m _ _ (by omega) hb.1 hb.2
  have hnot : ¬ codes.Nodup := by
    intro hnd
    have := nodup_of_lt_length_odd codes (m * m) hlt hnd
    omega
  rcases exists_dup_range_map_odd (m * m + 1) f hnot with ⟨i, j, hi, hj, hij, hf⟩
  have hbi := oddIter_bounds m i 0 0 (by omega) hm11 (by omega) (by omega)
  have hbj := oddIter_bounds m j 0 0 (by omega) hm11 (by omega) (by omega)
  have heq : oddIter m i (0, 0) = oddIter m j (0, 0) := by
    have := pairCodeOdd_inj m (oddIter m i (0, 0)).1 (oddIter m i (0, 0)).2
      (oddIter m j (0, 0)).1 (oddIter m j (0, 0)).2 (by omega) hbi.2 hbj.2 hf
    exact Prod.ext this.1 this.2
  have hji : oddIter m i (0, 0) = oddIter m i (oddIter m (j - i) (0, 0)) := by
    have hsum : i + (j - i) = j := by omega
    have := oddIter_add_left m i (j - i) (0, 0)
    rw [hsum] at this
    exact heq.trans this
  have hinj := oddIter_injective m i 0 0
    (oddIter m (j - i) (0, 0)).1 (oddIter m (j - i) (0, 0)).2
    hm11 hodd (by omega) (by omega)
    (oddIter_bounds m (j - i) 0 0 (by omega) hm11 (by omega) (by omega)).1
    (oddIter_bounds m (j - i) 0 0 (by omega) hm11 (by omega) (by omega)).2
    hji
  refine ⟨j - i, by omega, by omega, ?_⟩
  exact Prod.ext hinj.1.symm hinj.2.symm

theorem oddIter_mul_period (m L k : Nat) (hper : oddIter m L (0, 0) = (0, 0)) :
    oddIter m (L * k) (0, 0) = (0, 0) := by
  induction k with
  | zero => simp [oddIter]
  | succ k ih =>
    have : L * (k + 1) = L * k + L := by rw [Nat.mul_succ]
    rw [this, oddIter_add, ih, hper]

theorem oddIter_mod_period (m L n : Nat) (hL : 1 ≤ L)
    (hper : oddIter m L (0, 0) = (0, 0)) :
    oddIter m n (0, 0) = oddIter m (n % L) (0, 0) := by
  have hdiv : n = n % L + L * (n / L) := by
    have := Nat.div_add_mod n L
    omega
  conv => lhs; rw [hdiv]
  rw [oddIter_add_left, oddIter_mul_period m L (n / L) hper]

def oddPreIter (m : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | n + 1, p =>
    let q := oddPreIter m n p
    oddPre m q.1 q.2

theorem oddPreIter_bounds (m n a b : Nat) (hm11 : 11 ≤ m) (ha : a < m) (hb : b < m) :
    (oddPreIter m n (a, b)).1 < m ∧ (oddPreIter m n (a, b)).2 < m := by
  induction n generalizing a b with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    have hbnd := ih a b ha hb
    exact oddPre_bounds m (oddPreIter m n (a, b)).1 (oddPreIter m n (a, b)).2
      hm11 hbnd.1 hbnd.2

theorem oddPreIter_oddIter (m n y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy : y < m) (hz : z < m) :
    oddPreIter m n (oddIter m n (y, z)) = (y, z) := by
  induction n generalizing y z with
  | zero => rfl
  | succ n ih =>
    have hb := oddNext_bounds m y z (by omega) hm11 hy hz
    have hiter : oddIter m (n + 1) (y, z) = oddIter m n (oddNext m y z) :=
      oddIter_succ m n y z
    rw [hiter]
    change oddPre m (oddPreIter m n (oddIter m n (oddNext m y z))).1
        (oddPreIter m n (oddIter m n (oddNext m y z))).2 = (y, z)
    have := ih (oddNext m y z).1 (oddNext m y z).2 hb.1 hb.2
    rw [this]
    exact oddPre_oddNext m y z hm11 hodd hy hz

def oddOnOrigin (m y z : Nat) : Prop :=
  ∃ n, oddIter m n (0, 0) = (y, z)

theorem oddOnOrigin_pre (m y z L : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy : y < m) (hz : z < m) (hL1 : 1 ≤ L)
    (hper : oddIter m L (0, 0) = (0, 0))
    (h : oddOnOrigin m y z) :
    oddOnOrigin m (oddPre m y z).1 (oddPre m y z).2 := by
  rcases h with ⟨n, hn⟩
  let t := n % L
  have ht : oddIter m t (0, 0) = (y, z) := by
    have := oddIter_mod_period m L n hL1 hper
    rw [← hn]
    exact this.symm
  by_cases ht0 : t = 0
  · have ht' : oddIter m 0 (0, 0) = (y, z) := by
      simpa [ht0] using ht
    have hy0 : y = 0 := (Prod.mk.inj ht').1.symm
    have hz0 : z = 0 := (Prod.mk.inj ht').2.symm
    subst hy0; subst hz0
    refine ⟨L - 1, ?_⟩
    have hL : L - 1 + 1 = L := by omega
    have hstep := oddIter_apply_succ m (L - 1) 0 0
    have : oddNext m (oddIter m (L - 1) (0, 0)).1 (oddIter m (L - 1) (0, 0)).2 =
        (0, 0) := by
      rw [← hstep, hL, hper]
    have hb := oddIter_bounds m (L - 1) 0 0 (by omega) hm11 (by omega) (by omega)
    have hpre := oddPre_oddNext m (oddIter m (L - 1) (0, 0)).1
      (oddIter m (L - 1) (0, 0)).2 hm11 hodd hb.1 hb.2
    have horig : oddNext m (oddIter m (L - 1) (0, 0)).1
        (oddIter m (L - 1) (0, 0)).2 = (0, 0) := this
    have : oddPre m 0 0 =
        ((oddIter m (L - 1) (0, 0)).1, (oddIter m (L - 1) (0, 0)).2) := by
      have := hpre
      rw [horig] at this
      exact this
    simpa [this]
  · have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht0
    refine ⟨t - 1, ?_⟩
    have ht' : t - 1 + 1 = t := by omega
    have hstep := oddIter_apply_succ m (t - 1) 0 0
    have hnext : oddNext m (oddIter m (t - 1) (0, 0)).1
        (oddIter m (t - 1) (0, 0)).2 = (y, z) := by
      rw [← hstep, ht', ht]
    have hb := oddIter_bounds m (t - 1) 0 0 (by omega) hm11 (by omega) (by omega)
    have hpre := oddPre_oddNext m (oddIter m (t - 1) (0, 0)).1
      (oddIter m (t - 1) (0, 0)).2 hm11 hodd hb.1 hb.2
    rw [hnext] at hpre
    simpa [hpre]

theorem oddOnOrigin_preIter (m n y z L : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy : y < m) (hz : z < m) (hL1 : 1 ≤ L)
    (hper : oddIter m L (0, 0) = (0, 0))
    (h : oddOnOrigin m y z) :
    oddOnOrigin m (oddPreIter m n (y, z)).1 (oddPreIter m n (y, z)).2 := by
  induction n generalizing y z with
  | zero => exact h
  | succ n ih =>
    have hprev := ih y z hy hz h
    have hb := oddPreIter_bounds m n y z hm11 hy hz
    exact oddOnOrigin_pre m (oddPreIter m n (y, z)).1 (oddPreIter m n (y, z)).2
      L hm11 hodd hb.1 hb.2 hL1 hper hprev

theorem odd_section_cover (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy : y < m) (hz : z < m) :
    oddOnOrigin m y z := by
  rcases origin_period_odd m hm11 hodd with ⟨L, hL1, _, hper⟩
  rcases reaches_y0_odd m y z hm11 hodd hy hz with ⟨n, hn⟩
  let q := oddIter m n (y, z)
  have hqy : q.1 = 0 := hn
  have hbq := oddIter_bounds m n y z (by omega) hm11 hy hz
  have hslice : oddOnOrigin m q.1 q.2 := by
    have := y0_from_origin_odd m q.2 hm11 hodd hbq.2
    rcases this with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [hqy] using hk
  have hback := oddOnOrigin_preIter m n q.1 q.2 L hm11 hodd hbq.1 hbq.2 hL1 hper hslice
  have hinv := oddPreIter_oddIter m n y z hm11 hodd hy hz
  simpa [q, hinv] using hback

theorem secStep_odd (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m) :
    secStep m hm (sectionPoint m y z hy hz hm) =
      sectionPoint m (oddNext m y z).1 (oddNext m y z).2
        (oddNext_bounds m y z hm hm11 hy hz).1
        (oddNext_bounds m y z hm hm11 hy hz).2 hm := by
  have hx : (sectionPoint m y z hy hz hm).x = 0 := rfl
  unfold secStep
  rw [dite_eq_left hx]
  simpa [sectionPoint] using odd_firstReturn m hm hodd hm11 y z hy hz

theorem secOrbit_oddIter (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (n : Nat) :
    secOrbit m hm n =
      sectionPoint m (oddIter m n (0, 0)).1 (oddIter m n (0, 0)).2
        (oddIter_bounds m n 0 0 hm hm11 (by omega) (by omega)).1
        (oddIter_bounds m n 0 0 hm hm11 (by omega) (by omega)).2 hm := by
  induction n with
  | zero =>
    apply Vertex.ext <;> simp [secOrbit, origin, sectionPoint, oddIter]
  | succ n ih =>
    have hstep := secStep_odd m hm hodd hm11
      (oddIter m n (0, 0)).1 (oddIter m n (0, 0)).2
      (oddIter_bounds m n 0 0 hm hm11 (by omega) (by omega)).1
      (oddIter_bounds m n 0 0 hm hm11 (by omega) (by omega)).2
    change secStep m hm (secOrbit m hm n) = _
    rw [ih, hstep]
    apply Vertex.ext <;> simp [sectionPoint, oddIter_apply_succ]

theorem odd_sec_cover (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m) :
    ∀ y z, (hy : y < m) → (hz : z < m) →
      ∃ n, secOrbit m hm n = sectionPoint m y z hy hz hm := by
  intro y z hy hz
  rcases odd_section_cover m y z hm11 hodd hy hz with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have horb := secOrbit_oddIter m hm hodd hm11 n
  rw [horb]
  apply Vertex.ext <;> simp [sectionPoint, hn]

/-- For every odd `m ≥ 11`, the walk from `000` is a single cycle of length `m^3`. -/
theorem sb3_hamiltonian_odd (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m) :
    (∀ v, ∃ k, k < m * m * m ∧ iterate (next m hm) k (origin m hm) = v) ∧
      iterate (next m hm) (m * m * m) (origin m hm) = origin m hm := by
  have hcover := odd_sec_cover m hm hodd hm11
  have hhits := hits_of_section_cover m hm hcover
  have h := hits_all_hamiltonian m hm (fun v => by
    rcases hhits v with ⟨i, hi⟩
    exact ⟨i, hi⟩)
  exact ⟨h.1, h.2.1⟩

end KnuthEx225
