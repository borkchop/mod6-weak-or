import Mod6WeakOR.MatchingVector.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# CRT rank compression for `Z/6Z` matching-vector families

A residue modulo `6` vanishes exactly when both of its projections modulo
`2` and modulo `3` vanish. If those projections are supported on the first
`r2` and `r3` coordinates, the family truncates to dimension `max r2 r3`.
An invertible dual change of coordinates reduces the subspace form of the
hypothesis to this coordinate form.
-/

open Finset Matrix

namespace Mod6WeakOR
namespace MatchingVector

/-- Reduction `ZMod 6 → ZMod 2`. -/
def proj2 : ZMod 6 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)

/-- Reduction `ZMod 6 → ZMod 3`. -/
def proj3 : ZMod 6 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)

lemma proj2_eq_zero_iff (x : ZMod 6) : proj2 x = 0 ↔ 2 ∣ x.val := by
  have : NeZero 6 := ⟨by decide⟩
  rw [proj2, ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_eq_zero_iff]

lemma proj3_eq_zero_iff (x : ZMod 6) : proj3 x = 0 ↔ 3 ∣ x.val := by
  have : NeZero 6 := ⟨by decide⟩
  rw [proj3, ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_eq_zero_iff]

/-- A residue modulo `6` is zero iff both CRT projections are zero. -/
theorem zmod6_eq_zero_iff_proj (x : ZMod 6) :
    x = 0 ↔ proj2 x = 0 ∧ proj3 x = 0 := by
  constructor
  · intro hx
    subst hx
    simp
  · intro ⟨h2, h3⟩
    have d2 : 2 ∣ x.val := (proj2_eq_zero_iff x).1 h2
    have d3 : 3 ∣ x.val := (proj3_eq_zero_iff x).1 h3
    have d6 : 6 ∣ x.val := by
      simpa using Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) d2 d3
    have hval : x.val = 0 := Nat.eq_zero_of_dvd_of_lt d6 (ZMod.val_lt x)
    exact (ZMod.val_eq_zero x).1 hval

lemma ip_proj2 {m : ℕ} (u v : Fin m → ZMod 6) :
    proj2 (ip u v) = ∑ i, proj2 (u i) * proj2 (v i) := by
  simp [ip, map_sum, map_mul]

lemma ip_proj3 {m : ℕ} (u v : Fin m → ZMod 6) :
    proj3 (ip u v) = ∑ i, proj3 (u i) * proj3 (v i) := by
  simp [ip, map_sum, map_mul]

lemma eq_of_proj_eq {x y : ZMod 6} (h2 : proj2 x = proj2 y) (h3 : proj3 x = proj3 y) :
    x = y := by
  have : x - y = 0 := (zmod6_eq_zero_iff_proj (x - y)).2 ⟨by simp [h2], by simp [h3]⟩
  exact sub_eq_zero.mp this

/-- Restrict a vector to its first `d` coordinates. -/
def truncate {m d : ℕ} (h : d ≤ m) (u : Fin m → ZMod 6) : Fin d → ZMod 6 :=
  fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩

lemma sum_truncate_eq_ite {m d : ℕ} {R : Type*} [AddCommMonoid R]
    (h : d ≤ m) (f : Fin m → R) :
    (∑ i : Fin d, f ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩) =
      ∑ k : Fin m, if k.1 < d then f k else 0 := by
  classical
  let g : ℕ → R := fun k => if hk : k < m then (if k < d then f ⟨k, hk⟩ else 0) else 0
  have left :
      (∑ i : Fin d, f ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩) = ∑ k ∈ range d, g k := by
    refine Eq.trans ?_ (Finset.sum_range (n := d) (fun k => g k)).symm
    refine sum_congr rfl ?_
    intro i _
    have hkd : i.1 < d := i.2
    have hkm : i.1 < m := Nat.lt_of_lt_of_le hkd h
    simp [g, hkd, hkm]
  have right :
      (∑ k : Fin m, if k.1 < d then f k else 0) = ∑ k ∈ range m, g k := by
    refine Eq.trans ?_ (Finset.sum_range (n := m) (fun k => g k)).symm
    refine sum_congr rfl ?_
    intro k _
    have hkm : k.1 < m := k.2
    by_cases hkd : k.1 < d
    · simp [g, hkm, hkd]
    · simp [g, hkm, hkd]
  rw [left, right]
  refine sum_subset (range_mono h) ?_
  intro k hk hkd
  have hkm : k < m := mem_range.1 hk
  have hnd : ¬ k < d := fun hlt => hkd (mem_range.2 hlt)
  simp [g, hkm, hnd]

lemma proj2_ip_truncate {m d : ℕ} (h : d ≤ m) (u v : Fin m → ZMod 6)
    (hu : ∀ k : Fin m, d ≤ k.1 → proj2 (u k) = 0) :
    proj2 (ip (truncate h u) (truncate h v)) = proj2 (ip u v) := by
  rw [ip_proj2, ip_proj2]
  change (∑ i : Fin d, proj2 (u ⟨i.1, _⟩) * proj2 (v ⟨i.1, _⟩)) =
      ∑ k : Fin m, proj2 (u k) * proj2 (v k)
  rw [sum_truncate_eq_ite h (fun k => proj2 (u k) * proj2 (v k))]
  refine sum_congr rfl ?_
  intro k _
  split_ifs with hk
  · rfl
  · have : d ≤ k.1 := Nat.le_of_not_gt hk
    simp [hu k this]

lemma proj3_ip_truncate {m d : ℕ} (h : d ≤ m) (u v : Fin m → ZMod 6)
    (hu : ∀ k : Fin m, d ≤ k.1 → proj3 (u k) = 0) :
    proj3 (ip (truncate h u) (truncate h v)) = proj3 (ip u v) := by
  rw [ip_proj3, ip_proj3]
  change (∑ i : Fin d, proj3 (u ⟨i.1, _⟩) * proj3 (v ⟨i.1, _⟩)) =
      ∑ k : Fin m, proj3 (u k) * proj3 (v k)
  rw [sum_truncate_eq_ite h (fun k => proj3 (u k) * proj3 (v k))]
  refine sum_congr rfl ?_
  intro k _
  split_ifs with hk
  · rfl
  · have : d ≤ k.1 := Nat.le_of_not_gt hk
    simp [hu k this]

/-- Truncation preserves inner products when the discarded coordinates vanish
in both CRT projections. -/
theorem ip_truncate_of_support {m d : ℕ} (h : d ≤ m) (u v : Fin m → ZMod 6)
    (hu2 : ∀ k : Fin m, d ≤ k.1 → proj2 (u k) = 0)
    (hu3 : ∀ k : Fin m, d ≤ k.1 → proj3 (u k) = 0) :
    ip (truncate h u) (truncate h v) = ip u v :=
  eq_of_proj_eq (proj2_ip_truncate h u v hu2) (proj3_ip_truncate h u v hu3)

/-- Coordinate form of CRT rank compression. -/
theorem crt_rank_compress_coord {m M d : ℕ} (h : d ≤ m) (F : MVFamilyZ6 m M)
    (hu2 : ∀ i k, d ≤ k.1 → proj2 (F.u i k) = 0)
    (hu3 : ∀ i k, d ≤ k.1 → proj3 (F.u i k) = 0) :
    Nonempty (MVFamilyZ6 d M) :=
  ⟨{ u := fun i => truncate h (F.u i)
     v := fun i => truncate h (F.v i)
     diag := fun i => by
       simpa [ip_truncate_of_support h (F.u i) (F.v i) (hu2 i) (hu3 i)] using F.diag i
     off := fun i j hij => by
       simpa [ip_truncate_of_support h (F.u i) (F.v j) (hu2 i) (hu3 i)] using
         F.off i j hij }⟩

/-- Apply a matrix to a vector. -/
def matVec {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 6)) (u : Fin m → ZMod 6) :
    Fin m → ZMod 6 :=
  A.mulVec u

lemma ip_matVec {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 6))
    (u v : Fin m → ZMod 6) :
    ip (matVec A u) v = ip u (matVec A.transpose v) := by
  simp only [ip, matVec, mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro j _
  simp [transpose_apply]
  ring

/-- Dual action of an invertible matrix preserves inner products. -/
theorem ip_dual_action {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 6))
    (hA : IsUnit A.det) (u v : Fin m → ZMod 6) :
    ip (matVec A u) (matVec A⁻¹.transpose v) = ip u v := by
  have hInv : A.transpose * A⁻¹.transpose = 1 := by
    rw [← transpose_mul, Matrix.nonsing_inv_mul A hA, transpose_one]
  calc
    ip (matVec A u) (matVec A⁻¹.transpose v)
        = ip u (matVec A.transpose (matVec A⁻¹.transpose v)) := ip_matVec A u _
    _ = ip u (matVec (A.transpose * A⁻¹.transpose) v) := by
          simp [matVec, mulVec_mulVec]
    _ = ip u v := by simp [hInv, matVec]

/-- The dual transform of an MV family is again an MV family. -/
noncomputable def mv_dual_action {m M : ℕ} (F : MVFamilyZ6 m M)
    (A : Matrix (Fin m) (Fin m) (ZMod 6)) (hA : IsUnit A.det) :
    MVFamilyZ6 m M where
  u := fun i => matVec A (F.u i)
  v := fun i => matVec A⁻¹.transpose (F.v i)
  diag := fun i => by simpa [ip_dual_action A hA] using F.diag i
  off := fun i j hij => by simpa [ip_dual_action A hA] using F.off i j hij

/-- CRT rank compression, coordinate-support form, after recording the
ambient comparison `max r2 r3`. If the mod-2 projection of every `u`-vector
vanishes past `r2` and the mod-3 projection vanishes past `r3`, the family
embeds into dimension `max r2 r3`. -/
theorem crt_rank_compress {m M r2 r3 : ℕ}
    (h2 : r2 ≤ m) (h3 : r3 ≤ m) (F : MVFamilyZ6 m M)
    (hu2 : ∀ i k, r2 ≤ k.1 → proj2 (F.u i k) = 0)
    (hu3 : ∀ i k, r3 ≤ k.1 → proj3 (F.u i k) = 0) :
    Nonempty (MVFamilyZ6 (max r2 r3) M) := by
  refine crt_rank_compress_coord (d := max r2 r3) (max_le h2 h3) F ?_ ?_
  · intro i k hk
    exact hu2 i k (le_trans (le_max_left r2 r3) hk)
  · intro i k hk
    exact hu3 i k (le_trans (le_max_right r2 r3) hk)

/-- Subspace form: if a dual change of coordinates puts the mod-2 support
inside the first `r2` coordinates and the mod-3 support inside the first
`r3` coordinates, the family embeds into dimension `max r2 r3`.

The existence of such a change of coordinates, whenever the projections lie
in subspaces of those dimensions, is the usual basis-extension argument over
`ZMod 2` and `ZMod 3`, lifted by CRT. -/
theorem crt_rank_compress_of_dual {m M r2 r3 : ℕ}
    (h2 : r2 ≤ m) (h3 : r3 ≤ m) (F : MVFamilyZ6 m M)
    (A : Matrix (Fin m) (Fin m) (ZMod 6)) (hA : IsUnit A.det)
    (hu2 : ∀ i k, r2 ≤ k.1 → proj2 (matVec A (F.u i) k) = 0)
    (hu3 : ∀ i k, r3 ≤ k.1 → proj3 (matVec A (F.u i) k) = 0) :
    Nonempty (MVFamilyZ6 (max r2 r3) M) :=
  crt_rank_compress h2 h3 (mv_dual_action F A hA)
    (fun i k hk => by simpa [mv_dual_action] using hu2 i k hk)
    (fun i k hk => by simpa [mv_dual_action] using hu3 i k hk)

/-- Arithmetic certificate for the recorded local lift `87 × 196 = 17052`
and compressed dimension `max 48 48 = 48`. -/
theorem local_blitz_product_arith :
    87 * 196 = 17052 ∧ max 48 48 = 48 := by
  decide

end MatchingVector
end Mod6WeakOR
