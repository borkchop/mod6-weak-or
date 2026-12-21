import Mathlib

/-!
# Matching-vector families over `ZMod 6`

A family of size `M` in dimension `m` is a pair of lists
`u, v : Fin M → Fin m → ZMod 6` with diagonal inner product `0` and
off-diagonal inner product nonzero.
-/

open Finset

namespace Mod6WeakOR
namespace MatchingVector

/-- Standard inner product on `(ZMod 6)^m`. -/
def ip {m : ℕ} (u v : Fin m → ZMod 6) : ZMod 6 :=
  ∑ i, u i * v i

lemma ip_comm {m : ℕ} (u v : Fin m → ZMod 6) : ip u v = ip v u := by
  simp [ip, mul_comm]

lemma ip_add_left {m : ℕ} (u u' v : Fin m → ZMod 6) :
    ip (fun i => u i + u' i) v = ip u v + ip u' v := by
  simp [ip, add_mul, sum_add_distrib]

lemma ip_smul_left {m : ℕ} (c : ZMod 6) (u v : Fin m → ZMod 6) :
    ip (fun i => c * u i) v = c * ip u v := by
  simp [ip, mul_assoc, mul_sum]

/-- A `Z/6Z` matching-vector family of size `M` in dimension `m`. -/
structure MVFamilyZ6 (m M : ℕ) where
  u : Fin M → Fin m → ZMod 6
  v : Fin M → Fin m → ZMod 6
  diag : ∀ i, ip (u i) (v i) = 0
  off : ∀ i j, i ≠ j → ip (u i) (v j) ≠ 0

namespace MVFamilyZ6

variable {m M : ℕ} (F : MVFamilyZ6 m M)

/-- The inner product vanishes exactly on the diagonal. -/
lemma ip_eq_zero_iff (i j : Fin M) : ip (F.u i) (F.v j) = 0 ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    exact F.off i j hij h
  · intro h
    subst h
    exact F.diag i

end MVFamilyZ6

/-- Concatenate two coordinate blocks. -/
def join {a b : ℕ} (x : Fin a → ZMod 6) (y : Fin b → ZMod 6) :
    Fin (a + b) → ZMod 6 :=
  Fin.addCases x y

lemma ip_join {a b : ℕ} (x x' : Fin a → ZMod 6) (y y' : Fin b → ZMod 6) :
    ip (join x y) (join x' y') = ip x x' + ip y y' := by
  simp [ip, join, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

/-- Concatenate three coordinate blocks. -/
def join3 {a b c : ℕ} (x : Fin a → ZMod 6) (y : Fin b → ZMod 6)
    (z : Fin c → ZMod 6) : Fin (a + b + c) → ZMod 6 :=
  join (join x y) z

lemma ip_join3 {a b c : ℕ}
    (x x' : Fin a → ZMod 6) (y y' : Fin b → ZMod 6) (z z' : Fin c → ZMod 6) :
    ip (join3 x y z) (join3 x' y' z') = ip x x' + ip y y' + ip z z' := by
  simp [join3, ip_join, add_assoc]

/-- Kronecker product of two vectors, indexed by `Fin (m * n)`. -/
def kron {m n : ℕ} (u : Fin m → ZMod 6) (v : Fin n → ZMod 6) :
    Fin (m * n) → ZMod 6 :=
  fun k =>
    let p := finProdFinEquiv.symm k
    u p.1 * v p.2

lemma ip_kron {m n : ℕ} (u v : Fin m → ZMod 6) (u' v' : Fin n → ZMod 6) :
    ip (kron u u') (kron v v') = ip u v * ip u' v' := by
  classical
  have reindex :
      (∑ k : Fin (m * n), kron u u' k * kron v v' k) =
        ∑ p : Fin m × Fin n, (u p.1 * u' p.2) * (v p.1 * v' p.2) := by
    simpa [kron] using
      Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin m × Fin n => (u p.1 * u' p.2) * (v p.1 * v' p.2))
  simp only [ip]
  rw [reindex, Fintype.sum_prod_type]
  simp_rw [mul_mul_mul_comm]
  rw [← sum_mul_sum]

/-- Scale every coordinate by a constant. -/
def scale {m : ℕ} (c : ZMod 6) (u : Fin m → ZMod 6) : Fin m → ZMod 6 :=
  fun i => c * u i

lemma ip_scale_left {m : ℕ} (c : ZMod 6) (u v : Fin m → ZMod 6) :
    ip (scale c u) v = c * ip u v :=
  ip_smul_left c u v

lemma ip_scale_right {m : ℕ} (c : ZMod 6) (u v : Fin m → ZMod 6) :
    ip u (scale c v) = c * ip u v := by
  simp [ip, scale, mul_left_comm, mul_sum]

end MatchingVector
end Mod6WeakOR
